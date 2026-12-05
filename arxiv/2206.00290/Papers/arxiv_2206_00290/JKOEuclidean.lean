module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emmanuil H. Georgoulis, Michail Loulakis, and Asterios Tsiourvas, "Discrete Gradient Flow
Approximations of High Dimensional Evolution Partial Differential Equations via Deep Neural
Networks", arXiv:2206.00290 (v1), https://arxiv.org/abs/2206.00290. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2206_00290.JKO
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Data.Matrix.Sinkhorn.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.Data.EReal.Operations

/-!
# Euclidean JKO Wasserstein Gradient Flow and Sinkhorn–Knopp Approximation

This module formalizes the JKO minimizing movement scheme on Euclidean space `(ℝᵈ, volume)` and
the Sinkhorn–Knopp entropic optimal transport approximation from Sections 2 and 5 of
*Discrete Gradient Flow Approximations of High Dimensional Evolution Partial Differential Equations
via Deep Neural Networks* (`arXiv:2206.00290v1`), under standard Lean axioms:

1. **Euclidean JKO gradient flow against Lebesgue measure** (Section 2, lines 203–211):
   - Sequential narrow lower semicontinuity and Moreau–Yosida coercivity of `boltzmannEntropyW2`
     with respect to full Lebesgue measure `volume` on `ℝᵈ` via Gaussian tilting.
   - Existence (`jkoResolvent_nonempty_volume`) and uniqueness (`existsUnique_jkoStep_volume`) of
     each discrete JKO step `J_τ(μPrev)` on `P₂(ℝᵈ)`, discrete JKO sequences
     (`exists_jkoSequence_volume`), and continuous-time `1/2`-Hölder generalized minimizing
     movements as `τ_k → 0` (`exists_isGeneralizedMinimizingMovement_jko_volume`).
2. **Sinkhorn–Knopp entropic optimal transport** (Section 5, lines 846–851):
   - Gaussian Gibbs transport kernel `gibbsTransportKernel ε x y`
     (`K_{ij} = exp (-‖xᵢ - yⱼ‖² / ε)`), entrywise bounds in `(0, 1]`
     (`gibbsTransportKernel_pos_and_le_one`), strict positivity and Hilbert projective contraction
     (`sinkhorn_gibbs_contraction`), and convergence of Sinkhorn–Knopp plans
     (`exists_tendsto_sinkhornPlan_gibbs`).

## Main declarations

- `Papers.«arxiv-2206.00290».jkoResolvent_nonempty_volume`,
  `Papers.«arxiv-2206.00290».existsUnique_jkoStep_volume`,
  `Papers.«arxiv-2206.00290».exists_jkoSequence_volume`,
  `Papers.«arxiv-2206.00290».exists_isGeneralizedMinimizingMovement_jko_volume`
- `Papers.«arxiv-2206.00290».gibbsTransportKernel`,
  `Papers.«arxiv-2206.00290».gibbsTransportKernel_pos_and_le_one`,
  `Papers.«arxiv-2206.00290».sinkhorn_gibbs_contraction`,
  `Papers.«arxiv-2206.00290».exists_tendsto_sinkhornPlan_gibbs`

## Source correspondence

From `Operations-Research-template.tex` (`arXiv:2206.00290v1`):
Section 2 (`\label{eq:jko}`, lines 203–211) and Section 5 (lines 846–851).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00290

open Filter MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal ProbabilityTheory

local instance instFactOneLeTwoJKOEuclid : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-! ### Euclidean JKO Gradient Flow against Lebesgue Measure -/

section JKOEuclidean

private theorem integrable_exp_neg_mul_dist_sq_euclidean {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-(a * dist x (0 : EuclideanSpace ℝ (Fin d)) ^ (2 : ℝ≥0∞).toReal)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hprod : Integrable (fun v : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-a * (v i) ^ 2))
      (volume : Measure (Fin d → ℝ)) :=
    Integrable.fintype_prod (f := fun (_ : Fin d) (r : ℝ) ↦ Real.exp (-a * r ^ 2))
      (fun _ ↦ integrable_exp_neg_mul_sq ha)
  refine hprod.congr (.of_forall fun v ↦ ?_)
  simp only [Function.comp_apply, dist_zero_right, ENNReal.toReal_ofNat, Real.rpow_two,
    EuclideanSpace.real_norm_sq_eq]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private def diracZeroW2 (d : ℕ) : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) :=
  WassersteinSpace.mk (diracProba (0 : EuclideanSpace ℝ (Fin d)))
    (by
      have h : ((diracProba (0 : EuclideanSpace ℝ (Fin d)) :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) = Measure.dirac 0 := rfl
      rw [h]
      exact hasFiniteMoment_dirac (p := (2 : ℝ≥0∞)) (0 : EuclideanSpace ℝ (Fin d)))

private theorem integral_dist_sq_eq_wasserstein_dist_sq {d : ℕ}
    (μ : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    ∫ x, dist x (0 : EuclideanSpace ℝ (Fin d)) ^ (2 : ℝ≥0∞).toReal
        ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) =
      dist μ (diracZeroW2 d) ^ 2 := by
  set E := EuclideanSpace ℝ (Fin d)
  have h1 : dist μ (diracZeroW2 d) =
      (wassersteinEDist 2 ((μ : ProbabilityMeasure E) : Measure E)
        ((diracZeroW2 d : ProbabilityMeasure E) : Measure E)).toReal :=
    WassersteinSpace.dist_def μ (diracZeroW2 d)
  rw [h1]
  have hdir : ((diracZeroW2 d : ProbabilityMeasure E) : Measure E) = Measure.dirac (0 : E) := by
    rw [diracZeroW2, WassersteinSpace.coe_mk]
    rfl
  rw [hdir, wassersteinEDist_dirac_right measurable_edist]
  have hmeas_ed : Measurable (fun y : E ↦ edist y (0 : E)) :=
    measurable_edist.comp (measurable_id.prodMk measurable_const)
  have hpow : (eLpNorm (fun y : E ↦ edist y (0 : E)) 2
      ((μ : ProbabilityMeasure E) : Measure E)).toReal ^ 2 =
      (∫⁻ y, edist y (0 : E) ^ (2 : ℝ≥0∞).toReal
        ∂((μ : ProbabilityMeasure E) : Measure E)).toReal := by
    rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast,
      show ((2 : ℕ) : ℝ) = (2 : ℝ≥0∞).toReal by simp,
      eLpNorm_rpow_eq_lintegral (p := (2 : ℝ≥0∞)) (f := fun y : E ↦ edist y (0 : E))
        (by norm_num) (by simp) hmeas_ed.aemeasurable]
  rw [hpow, ← integral_toReal]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [edist_dist, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal dist_nonneg]
  · exact (hmeas_ed.pow_const _).aemeasurable
  · exact .of_forall fun x ↦ lt_top_iff_ne_top.mpr
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (edist_ne_top x 0))

private theorem liminf_add_coe_ereal (u : ℕ → EReal) (r : ℝ) :
    liminf (fun n ↦ u n + (r : EReal)) atTop = liminf u atTop + (r : EReal) := by
  let e : EReal ≃o EReal :=
    { toFun := fun z ↦ z + (r : EReal)
      invFun := fun z ↦ z - (r : EReal)
      left_inv := fun z ↦ by
        induction z with
        | bot => simp
        | top => simp
        | coe x => simp [← EReal.coe_add, ← EReal.coe_sub]
      right_inv := fun z ↦ by
        induction z with
        | bot => simp
        | top => simp
        | coe x => simp [← EReal.coe_sub, ← EReal.coe_add]
      map_rel_iff' := fun {a b} ↦ by
        induction a <;> induction b <;>
          simp [← EReal.coe_add, EReal.coe_le_coe_iff] }
  exact (OrderIso.liminf_apply e).symm

/-- Existence of a finite-entropy law in `P₂(ℝᵈ)` against Lebesgue measure (the uniform
distribution on the unit closed ball `Metric.closedBall 0 1`). -/
private theorem exists_boltzmannEntropy_ne_top_volume (d : ℕ) :
    ∃ μ : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
      boltzmannEntropyW2 (volume : Measure (EuclideanSpace ℝ (Fin d))) μ ≠ ⊤ := by
  set E := EuclideanSpace ℝ (Fin d)
  set s : Set E := Metric.closedBall (0 : E) 1
  have hs_meas : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  have hs_bdd : Bornology.IsBounded s := Metric.isBounded_closedBall
  have hs_pos : (volume : Measure E) s ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono Metric.ball_subset_closedBall))
    exact Metric.measure_ball_pos volume (0 : E) zero_lt_one
  have hs_fin : (volume : Measure E) s ≠ ⊤ := measure_closedBall_lt_top.ne
  obtain ⟨μ, hμ_eq, -, -⟩ :=
    WassersteinSpace.exists_coe_eq_cond (p := 2) (m := (volume : Measure E))
      hs_meas hs_bdd hs_pos hs_fin
  refine ⟨μ, ?_⟩
  rw [boltzmannEntropyW2_def, hμ_eq]
  have hdensity : ((volume : Measure E)[|s]) =
      (volume : Measure E).withDensity
        (fun x : E ↦ (s.indicator (fun _ ↦ ((volume : Measure E) s)⁻¹.toNNReal) x : ℝ≥0)) := by
    ext t ht
    rw [ProbabilityTheory.cond_apply hs_meas, MeasureTheory.withDensity_apply _ ht]
    have hinv : ((((volume : Measure E) s)⁻¹.toNNReal : ℝ≥0) : ℝ≥0∞) =
        ((volume : Measure E) s)⁻¹ :=
      ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hs_pos)
    have hfn : ∀ x,
        ((s.indicator (fun _ ↦ ((volume : Measure E) s)⁻¹.toNNReal) x : ℝ≥0) : ℝ≥0∞) =
          s.indicator (fun _ ↦ ((volume : Measure E) s)⁻¹) x := fun x ↦ by
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hinv]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.coe_zero]
    simp_rw [hfn]
    rw [lintegral_indicator hs_meas, lintegral_const, Measure.restrict_restrict hs_meas,
      Measure.restrict_apply_univ]
  have hmeas_f : AEMeasurable
      (fun x : E ↦ s.indicator (fun _ ↦ ((volume : Measure E) s)⁻¹.toNNReal) x)
      (volume : Measure E) :=
    (measurable_const.indicator hs_meas).aemeasurable
  rw [hdensity, boltzmannEntropy_withDensity hmeas_f]
  have hint : Integrable (fun x : E ↦
      ((s.indicator (fun _ ↦ ((volume : Measure E) s)⁻¹.toNNReal) x : ℝ≥0) : ℝ) *
        Real.log ((s.indicator (fun _ ↦ ((volume : Measure E) s)⁻¹.toNNReal) x : ℝ≥0) : ℝ))
      (volume : Measure E) := by
    have hpt : (fun x : E ↦
        ((s.indicator (fun _ ↦ ((volume : Measure E) s)⁻¹.toNNReal) x : ℝ≥0) : ℝ) *
          Real.log ((s.indicator (fun _ ↦ ((volume : Measure E) s)⁻¹.toNNReal) x : ℝ≥0) : ℝ)) =
        s.indicator (fun _ ↦ (((volume : Measure E) s)⁻¹.toNNReal : ℝ) *
          Real.log (((volume : Measure E) s)⁻¹.toNNReal : ℝ)) := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [hpt]
    exact (integrableOn_const hs_fin).integrable_indicator hs_meas
  rw [potentialEnergy_of_integrable hint]
  exact EReal.coe_ne_top _

/-- Sequential narrow lower semicontinuity of `boltzmannEntropyW2 volume` on `P₂(ℝᵈ)` along
`W₂`-bounded sequences via Gaussian tilting. -/
private theorem boltzmannEntropyW2_le_liminf_volume {d : ℕ}
    {v : ℕ → WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    {ν : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hv_bdd : Bornology.IsBounded (range v))
    (hv_tend : Tendsto (fun n ↦ (v n : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))
      atTop (𝓝 (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))) :
    boltzmannEntropyW2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ν ≤
      liminf (fun n ↦ boltzmannEntropyW2 (volume : Measure (EuclideanSpace ℝ (Fin d))) (v n))
        atTop := by
  set E := EuclideanSpace ℝ (Fin d)
  set m : Measure E := volume
  have hm_ne : NeZero m := inferInstance
  let δ0 : WassersteinSpace 2 E := diracZeroW2 d
  obtain ⟨R, hR⟩ := hv_bdd.subset_closedBall δ0
  set B : ℝ := max R 0 ^ 2
  have hB_nonneg : 0 ≤ B := sq_nonneg _
  have hM2_le : ∀ n,
      ∫ x, dist x (0 : E) ^ (2 : ℝ≥0∞).toReal
        ∂((v n : ProbabilityMeasure E) : Measure E) ≤ B := by
    intro n
    have hdist : dist (v n) δ0 ≤ max R 0 :=
      (Metric.mem_closedBall.mp (hR ⟨n, rfl⟩)).trans (le_max_left R 0)
    rw [integral_dist_sq_eq_wasserstein_dist_sq (v n)]
    exact pow_le_pow_left₀ dist_nonneg hdist 2
  have h_eps : ∀ ε : ℝ, 0 < ε →
      boltzmannEntropyW2 m ν ≤
        liminf (fun n ↦ boltzmannEntropyW2 m (v n)) atTop + ((ε * B : ℝ) : EReal) := by
    intro ε hε
    have hm_eps : Integrable
        (fun x : E ↦ Real.exp (-(ε * dist x (0 : E) ^ (2 : ℝ≥0∞).toReal))) m :=
      integrable_exp_neg_mul_dist_sq_euclidean hε
    have := isProbabilityMeasure_tilted hm_eps
    let Rε : ProbabilityMeasure E :=
      ⟨m.tilted fun x ↦ -(ε * dist x (0 : E) ^ (2 : ℝ≥0∞).toReal),
        isProbabilityMeasure_tilted hm_eps⟩
    set logZ : ℝ := Real.log (∫ x, Real.exp (-(ε * dist x (0 : E) ^ (2 : ℝ≥0∞).toReal)) ∂m)
    have hlsc : LowerSemicontinuous fun μ : ProbabilityMeasure E ↦
        (InformationTheory.klDiv (μ : Measure E) (Rε : Measure E) : EReal) := by
      have h1 : LowerSemicontinuous fun μ : ProbabilityMeasure E ↦
          InformationTheory.klDiv (μ : Measure E) (Rε : Measure E) :=
        lowerSemicontinuous_klDiv_probabilityMeasure.comp (continuous_id.prodMk continuous_const)
      exact continuous_coe_ennreal_ereal.comp_lowerSemicontinuous h1
        fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h
    have hkl_lim :
        (InformationTheory.klDiv ((ν : ProbabilityMeasure E) : Measure E)
            (Rε : Measure E) : EReal) ≤
          liminf (fun n ↦ (InformationTheory.klDiv ((v n : ProbabilityMeasure E) : Measure E)
            (Rε : Measure E) : EReal)) atTop :=
      (hlsc.le_liminf (ν : ProbabilityMeasure E)).trans hv_tend.liminf_le_liminf_comp
    have hM_nonneg : 0 ≤ ∫ x, dist x (0 : E) ^ (2 : ℝ≥0∞).toReal
        ∂((ν : ProbabilityMeasure E) : Measure E) :=
      integral_nonneg fun _ ↦ by positivity
    have hν_le : boltzmannEntropyW2 m ν ≤
        (InformationTheory.klDiv ((ν : ProbabilityMeasure E) : Measure E)
            (Rε : Measure E) : EReal) +
          ((-logZ : ℝ) : EReal) := by
      rw [boltzmannEntropyW2_def, WassersteinSpace.boltzmannEntropy_eq_klDiv_tilted_add hm_eps ν]
      exact add_le_add_right (EReal.coe_le_coe_iff.mpr (by nlinarith)) _
    have hvn_le : ∀ n,
        (InformationTheory.klDiv ((v n : ProbabilityMeasure E) : Measure E)
            (Rε : Measure E) : EReal) +
          ((-logZ : ℝ) : EReal) ≤ boltzmannEntropyW2 m (v n) + ((ε * B : ℝ) : EReal) := by
      intro n
      rw [boltzmannEntropyW2_def,
        WassersteinSpace.boltzmannEntropy_eq_klDiv_tilted_add hm_eps (v n),
        add_assoc, ← EReal.coe_add]
      exact add_le_add_right (EReal.coe_le_coe_iff.mpr (by nlinarith [hM2_le n])) _
    calc boltzmannEntropyW2 m ν
        ≤ (InformationTheory.klDiv ((ν : ProbabilityMeasure E) : Measure E)
              (Rε : Measure E) : EReal) + ((-logZ : ℝ) : EReal) := hν_le
      _ ≤ liminf (fun n ↦ (InformationTheory.klDiv ((v n : ProbabilityMeasure E) : Measure E)
            (Rε : Measure E) : EReal)) atTop + ((-logZ : ℝ) : EReal) :=
          add_le_add_left hkl_lim _
      _ = liminf (fun n ↦ (InformationTheory.klDiv ((v n : ProbabilityMeasure E) : Measure E)
            (Rε : Measure E) : EReal) + ((-logZ : ℝ) : EReal)) atTop :=
          (liminf_add_coe_ereal _ (-logZ)).symm
      _ ≤ liminf (fun n ↦ boltzmannEntropyW2 m (v n) + ((ε * B : ℝ) : EReal)) atTop :=
          liminf_le_liminf (.of_forall hvn_le)
      _ = liminf (fun n ↦ boltzmannEntropyW2 m (v n)) atTop + ((ε * B : ℝ) : EReal) :=
          liminf_add_coe_ereal _ (ε * B)
  set L : EReal := liminf (fun n ↦ boltzmannEntropyW2 m (v n)) atTop
  rcases eq_or_ne L ⊤ with htop | hne_top
  · rw [htop]; exact le_top
  · rcases eq_or_ne L ⊥ with hbot | hne_bot
    · have h1 := h_eps 1 zero_lt_one
      rw [hbot, EReal.bot_add] at h1
      exact h1.trans_eq hbot.symm
    · have hL_eq : L = ((L.toReal : ℝ) : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
      rcases eq_or_ne (boltzmannEntropyW2 m ν) ⊥ with hνbot | hν_ne_bot
      · rw [hνbot]; exact bot_le
      · have hν_ne_top : boltzmannEntropyW2 m ν ≠ ⊤ := by
          intro hνtop
          have h1 := h_eps 1 zero_lt_one
          rw [hνtop, hL_eq, ← EReal.coe_add] at h1
          exact EReal.coe_ne_top _ (top_le_iff.mp h1)
        rw [← EReal.coe_toReal hν_ne_top hν_ne_bot, hL_eq, EReal.coe_le_coe_iff]
        by_contra hlt
        push Not at hlt
        set δ : ℝ := (boltzmannEntropyW2 m ν).toReal - L.toReal
        have hδ : 0 < δ := sub_pos.mpr hlt
        have hstep := h_eps (δ / (2 * (B + 1))) (by positivity)
        rw [← EReal.coe_toReal hν_ne_top hν_ne_bot, hL_eq, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hstep
        have hsmall : δ / (2 * (B + 1)) * B < δ := by
          have h1 : B < 2 * (B + 1) := by linarith
          have h2 : δ * B < δ * (2 * (B + 1)) := mul_lt_mul_of_pos_left h1 hδ
          have hpos : 0 < 2 * (B + 1) := by positivity
          rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
          exact h2
        linarith

/-- Coercivity lower bound `moreauYosida (boltzmannEntropyW2 volume) τ μPrev ≠ ⊥` on `P₂(ℝᵈ)` for
any positive time step `τ > 0`. -/
private theorem moreauYosida_boltzmannEntropyW2_ne_bot_volume {d : ℕ} {τ : ℝ≥0} (hτ : 0 < τ)
    (μPrev : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    moreauYosida (boltzmannEntropyW2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) τ μPrev ≠
      ⊥ := by
  set E := EuclideanSpace ℝ (Fin d)
  set m : Measure E := volume
  have hm_ne : NeZero m := inferInstance
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  set a : ℝ := 1 / (8 * (τ : ℝ))
  have ha_pos : 0 < a := by positivity
  have hm_gauss : Integrable
      (fun x : E ↦ Real.exp (-(a * dist x (0 : E) ^ (2 : ℝ≥0∞).toReal))) m :=
    integrable_exp_neg_mul_dist_sq_euclidean ha_pos
  let δ0 : WassersteinSpace 2 E := diracZeroW2 d
  set C0 : ℝ := -2 * a * dist μPrev δ0 ^ 2 -
    Real.log (∫ x, Real.exp (-(a * dist x (0 : E) ^ (2 : ℝ≥0∞).toReal)) ∂m)
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot C0) ?_
  refine le_moreauYosida_iff.2 fun ν _ ↦ ?_
  have hlower :=
    boltzmannEntropy_lower_bound_of_integrable_exp (a := a) (x₀ := (0 : E)) hm_gauss ν
  rw [integral_dist_sq_eq_wasserstein_dist_sq ν] at hlower
  have htri : dist ν δ0 ^ 2 ≤ 2 * dist μPrev ν ^ 2 + 2 * dist μPrev δ0 ^ 2 := by
    have h1 : dist ν δ0 ≤ dist μPrev ν + dist μPrev δ0 := by
      rw [dist_comm μPrev ν]
      exact dist_triangle ν μPrev δ0
    nlinarith [sq_nonneg (dist μPrev ν - dist μPrev δ0), dist_nonneg (x := ν) (y := δ0)]
  have hpen_eq : ((edist μPrev ν ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
      ((dist μPrev ν ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
    have hfin : edist μPrev ν ^ 2 / (2 * (τ : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.pow_ne_top (edist_ne_top μPrev ν))
        (by simp [ne_of_gt hτ])
    rw [← EReal.coe_ennreal_toReal hfin, ENNReal.toReal_div, ENNReal.toReal_pow,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.coe_toReal, dist_edist]
  rw [hpen_eq]
  have hcombine :
      ((C0 : ℝ) : EReal) ≤
        ((-(a * dist ν δ0 ^ 2) -
          Real.log (∫ x, Real.exp (-(a * dist x (0 : E) ^ (2 : ℝ≥0∞).toReal)) ∂m) : ℝ) : EReal) +
        ((dist μPrev ν ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hcoef : 2 * a ≤ 1 / (2 * (τ : ℝ)) := by
      have hτ_ne : (τ : ℝ) ≠ 0 := hτ_pos.ne'
      have hcalc : 2 * a = 1 / (4 * (τ : ℝ)) := by
        simp only [a]; field_simp [hτ_ne]; ring
      rw [hcalc]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hterm : 2 * a * dist μPrev ν ^ 2 ≤ dist μPrev ν ^ 2 / (2 * (τ : ℝ)) := by
      rw [div_eq_mul_one_div, mul_comm (dist μPrev ν ^ 2)]
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    simp only [C0]
    nlinarith
  exact hcombine.trans (add_le_add_left hlower _)

/-- **Existence of the JKO step on Euclidean space `ℝᵈ` with full Lebesgue measure**:
for any dimension `d : ℕ`, any time step `τ > 0`, and any initial law `μPrev ∈ P₂(ℝᵈ)`, the JKO
resolvent `J_τ(μPrev)` for the Boltzmann entropy `Ent_volume` is nonempty. -/
theorem jkoResolvent_nonempty_volume {d : ℕ} {τ : ℝ≥0} (hτ : 0 < τ)
    (μPrev : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    (moreauYosidaResolvent (boltzmannEntropyW2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      τ μPrev).Nonempty :=
  WassersteinSpace.moreauYosidaResolvent_nonempty_of_properSpace
    (τ₀ := τ + τ) (μ₀ := μPrev)
    (fun _ _ hbdd hv ↦ boltzmannEntropyW2_le_liminf_volume hbdd hv)
    (lt_add_of_pos_right τ hτ)
    (moreauYosida_boltzmannEntropyW2_ne_bot_volume (add_pos hτ hτ) μPrev) μPrev

/-- **Existence and uniqueness (`∃!`) of the JKO step on `ℝᵈ` against full Lebesgue measure**:
for any dimension `d : ℕ`, any time step `τ > 0`, and any `μPrev ∈ P₂(ℝᵈ)`, there exists a
**unique** minimizer `μ ∈ P₂(ℝᵈ)` of `(1 / 2) W₂(μPrev, μ)² + τ Ent_volume(μ)`. -/
theorem existsUnique_jkoStep_volume {d : ℕ} {τ : ℝ≥0} (hτ : 0 < τ)
    (μPrev : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    ∃! μ : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
      μ ∈ moreauYosidaResolvent
        (boltzmannEntropyW2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) τ μPrev := by
  obtain ⟨μ, hμ⟩ := jkoResolvent_nonempty_volume hτ μPrev
  have hm_gauss : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-((1 : ℝ) * dist x (0 : EuclideanSpace ℝ (Fin d)) ^ (2 : ℝ≥0∞).toReal)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    integrable_exp_neg_mul_dist_sq_euclidean zero_lt_one
  have hsub := subsingleton_jkoResolvent_of_integrable_exp hm_gauss hτ μPrev
    (exists_boltzmannEntropy_ne_top_volume d)
  exact ⟨μ, hμ, fun ν hν ↦ hsub hν hμ⟩

/-- **Existence of the unique discrete JKO gradient flow sequence on `ℝᵈ` with full Lebesgue
measure**: for every `τ > 0` and `μ₀ ∈ P₂(ℝᵈ)`, there exists a JKO minimizing-movement sequence
`{u^k}` with monotone nonincreasing Boltzmann entropy and discrete energy-dissipation inequality. -/
theorem exists_jkoSequence_volume {d : ℕ} {τ : ℝ≥0} (hτ : 0 < τ)
    (μ₀ : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    ∃ u : ℕ → WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
      u 0 = μ₀ ∧
      (∀ k, u (k + 1) ∈ moreauYosidaResolvent
        (boltzmannEntropyW2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) τ (u k)) ∧
      Antitone (fun k ↦ boltzmannEntropyW2 (volume : Measure (EuclideanSpace ℝ (Fin d))) (u k)) ∧
      (∀ N, boltzmannEntropyW2 (volume : Measure (EuclideanSpace ℝ (Fin d))) (u N) +
        ((∑ k ∈ Finset.range N, edist (u k) (u (k + 1)) ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal) ≤
          boltzmannEntropyW2 (volume : Measure (EuclideanSpace ℝ (Fin d))) (u 0)) := by
  have hstep : ∀ μ : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
      (moreauYosidaResolvent
        (boltzmannEntropyW2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) τ μ).Nonempty :=
    fun μ ↦ jkoResolvent_nonempty_volume hτ μ
  let u : ℕ → WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) :=
    Nat.rec μ₀ (fun _ prev ↦ (hstep prev).choose)
  have hu0 : u 0 = μ₀ := rfl
  have hures : ∀ k, u (k + 1) ∈ moreauYosidaResolvent
      (boltzmannEntropyW2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) τ (u k) :=
    fun k ↦ (hstep (u k)).choose_spec
  refine ⟨u, hu0, hures, ?_, ?_⟩
  · intro i j hij
    exact antitone_comp_of_forall_mem_moreauYosidaResolvent hures hij
  · intro N
    exact apply_add_sum_le_of_forall_mem_moreauYosidaResolvent hures N

/-- **Continuous-time generalized minimizing movement limit on `(ℝᵈ, volume)`**: from every
finite-entropy initial law `μ₀ ∈ P₂(ℝᵈ)`, there exists a generalized minimizing movement curve
`u : ℝ → P₂(ℝᵈ)` of the Boltzmann entropy `boltzmannEntropyW2 volume` with respect to narrow
convergence as the time step `τ_k → 0`, starting at `u 0 = μ₀` and `1/2`-Hölder continuous in
`W₂` on every bounded interval `[0, T]`. -/
theorem exists_isGeneralizedMinimizingMovement_jko_volume {d : ℕ}
    (μ₀ : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (hμ₀ : boltzmannEntropyW2 (volume : Measure (EuclideanSpace ℝ (Fin d))) μ₀ ≠ ⊤) :
    ∃ u : ℝ → WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
      IsGeneralizedMinimizingMovement
        (fun μ : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦
          Filter.comap
            (fun ν : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦
              (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))
            (𝓝 (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))))
        (boltzmannEntropyW2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) μ₀ u ∧
      u 0 = μ₀ ∧
      ∀ T : ℝ, ∃ C : ℝ≥0, HolderOnWith C (1 / 2) u (Set.Icc 0 T) := by
  refine exists_isGeneralizedMinimizingMovement
    (l := fun μ : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦
      Filter.comap
        (fun ν : WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦
          (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))
        (𝓝 (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))))
    (φ := boltzmannEntropyW2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (τ₀ := 1) (x₁ := μ₀) ?_ ?_ ?_ ?_ zero_lt_one
    (moreauYosida_boltzmannEntropyW2_ne_bot_volume zero_lt_one μ₀)
    (edist_ne_top μ₀ μ₀) hμ₀
  · intro y
    exact Filter.map_le_iff_le_comap.mp (by simp)
  · intro v w y z hv hw
    rw [Filter.tendsto_comap_iff] at hv hw
    simpa only [WassersteinSpace.edist_def, Function.comp_apply] using
      wassersteinEDist_le_liminf hv hw 2
  · intro v y hdiam hv
    exact boltzmannEntropyW2_le_liminf_volume
      (Metric.isBounded_iff_ediam_ne_top.mpr hdiam) (Filter.tendsto_comap_iff.mp hv)
  · intro _ v hdiam _
    have hbdd : Bornology.IsBounded (range v) := Metric.isBounded_iff_ediam_ne_top.mpr hdiam
    have htight := WassersteinSpace.isTightMeasureSet_of_isBounded hbdd
    obtain ⟨y, ψ, hψ, hlim⟩ :=
      WassersteinSpace.exists_strictMono_tendsto_of_isBounded_of_isTightMeasureSet hbdd htight
    exact ⟨y, ψ, hψ, Filter.tendsto_comap_iff.mpr hlim⟩

end JKOEuclidean

/-! ### Sinkhorn–Knopp Entropic Optimal Transport Approximation -/

section Sinkhorn

/-- The Gaussian Gibbs transport kernel `K_{ij} = exp (-‖xᵢ - yⱼ‖² / ε)` on finite point clouds
`{xᵢ}_{i ∈ ι}` and `{yⱼ}_{j ∈ κ}` in `ℝᵈ` with entropic regularization parameter `ε`. -/
def gibbsTransportKernel {d : ℕ} {ι κ : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (y : κ → EuclideanSpace ℝ (Fin d)) :
    Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ Real.exp (-‖x i - y j‖ ^ 2 / ε)

lemma gibbsTransportKernel_def {d : ℕ} {ι κ : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (y : κ → EuclideanSpace ℝ (Fin d)) :
    gibbsTransportKernel ε x y = Matrix.of fun i j ↦ Real.exp (-‖x i - y j‖ ^ 2 / ε) := by rfl

@[simp]
lemma gibbsTransportKernel_apply {d : ℕ} {ι κ : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (y : κ → EuclideanSpace ℝ (Fin d)) (i : ι) (j : κ) :
    gibbsTransportKernel ε x y i j = Real.exp (-‖x i - y j‖ ^ 2 / ε) := by rfl

/-- For any positive entropic regularization `ε > 0`, every entry of the Gaussian Gibbs kernel
lies in `(0, 1]` (strictly positive and bounded above by `1`). -/
theorem gibbsTransportKernel_pos_and_le_one {d : ℕ} {ι κ : Type*} {ε : ℝ} (hε : 0 < ε)
    (x : ι → EuclideanSpace ℝ (Fin d)) (y : κ → EuclideanSpace ℝ (Fin d)) (i : ι) (j : κ) :
    0 < gibbsTransportKernel ε x y i j ∧ gibbsTransportKernel ε x y i j ≤ 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [gibbsTransportKernel_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hε.le

/-- **Strict positivity and Hilbert projective contraction of the Sinkhorn–Knopp step for the
Gaussian Gibbs kernel**: for any nonempty finite point clouds `{xᵢ}, {yⱼ} ⊂ ℝᵈ`, any regularization
`ε > 0`, and strictly positive marginal weights `a, b`, the Sinkhorn–Knopp step preserves strict
positivity of both row and column scaling factors, the contraction factor `tanh (Δ(K) / 4) ^ 2`
satisfies `0 ≤ tanh (Δ(K) / 4) ^ 2 < 1`, and `Matrix.sinkhornStep K a b` contracts Hilbert's
projective metric by `tanh (Δ(K) / 4) ^ 2`. -/
theorem sinkhorn_gibbs_contraction {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {ε : ℝ} (hε : 0 < ε)
    (x : ι → EuclideanSpace ℝ (Fin d)) (y : κ → EuclideanSpace ℝ (Fin d))
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    (∀ i, 0 < (gibbsTransportKernel ε x y).sinkhornStep a b u i) ∧
    (∀ j, 0 < (gibbsTransportKernel ε x y).transpose.sinkhornUpdate b u j) ∧
    Real.tanh ((gibbsTransportKernel ε x y).projectiveDiameter / 4) ^ 2 < 1 ∧
    hilbertProjectiveDist
        ((gibbsTransportKernel ε x y).sinkhornStep a b u)
        ((gibbsTransportKernel ε x y).sinkhornStep a b v) ≤
      Real.tanh ((gibbsTransportKernel ε x y).projectiveDiameter / 4) ^ 2 *
        hilbertProjectiveDist u v := by
  have hKpos : ∀ i j, 0 < gibbsTransportKernel ε x y i j :=
    fun i j ↦ (gibbsTransportKernel_pos_and_le_one hε x y i j).1
  refine ⟨Matrix.sinkhornStep_pos hKpos ha hb hu,
    Matrix.sinkhornUpdate_pos (fun j i ↦ by simpa using hKpos i j) hb hu, ?_, ?_⟩
  · have hnonneg : 0 ≤ Real.tanh ((gibbsTransportKernel ε x y).projectiveDiameter / 4) :=
      Matrix.tanh_projectiveDiameter_div_four_nonneg _
    have hlt1 : Real.tanh ((gibbsTransportKernel ε x y).projectiveDiameter / 4) < 1 :=
      Real.tanh_lt_one _
    nlinarith
  · apply Matrix.hilbertProjectiveDist_sinkhornStep_le hKpos
    all_goals first | exact hb | exact hu | exact hv
  /-
  -/

/-- **Convergence of the Sinkhorn–Knopp iteration for the Gaussian Gibbs kernel**:
for any nonempty finite point clouds `{xᵢ}, {yⱼ} ⊂ ℝᵈ`, any regularization `ε > 0`, and strictly
positive equal-mass marginal weights `a, b` (`∑ i, a i = ∑ j, b j`), the common total mass is
strictly positive and there exists a diagonal scaling `P` of `K = gibbsTransportKernel ε x y` with
marginals `(a, b)` to which the Sinkhorn–Knopp plans converge (with strictly positive row iterates)
from every strictly positive initial row-scaling vector `u₀`. -/
theorem exists_tendsto_sinkhornPlan_gibbs {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {ε : ℝ} (hε : 0 < ε)
    (x : ι → EuclideanSpace ℝ (Fin d)) (y : κ → EuclideanSpace ℝ (Fin d))
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hmass : ∑ i, a i = ∑ j, b j) :
    0 < ∑ i, a i ∧ 0 < ∑ j, b j ∧
    ∃ (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ),
      Matrix.IsDiagonalScaling P (gibbsTransportKernel ε x y) u v ∧
      Matrix.HasMarginals P a b ∧
      (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      ∀ (u₀ : ι → ℝ), (∀ i, 0 < u₀ i) →
        (∀ n i, 0 < ((gibbsTransportKernel ε x y).sinkhornStep a b)^[n] u₀ i) ∧
        Tendsto (fun n ↦ (gibbsTransportKernel ε x y).sinkhornPlan a b
            (((gibbsTransportKernel ε x y).sinkhornStep a b)^[n] u₀))
          atTop (𝓝 P) := by
  have hKpos : ∀ i j, 0 < gibbsTransportKernel ε x y i j :=
    fun i j ↦ (gibbsTransportKernel_pos_and_le_one hε x y i j).1
  have ha_sum : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hb_sum : 0 < ∑ j, b j := Finset.sum_pos (fun j _ ↦ hb j) Finset.univ_nonempty
  obtain ⟨u, v, hu, hv, hrow, hcol⟩ := Matrix.exists_sinkhorn_scaling hKpos ha hb hmass
  let P : Matrix ι κ ℝ := Matrix.of fun i j ↦ u i * gibbsTransportKernel ε x y i j * v j
  have hP : Matrix.IsDiagonalScaling P (gibbsTransportKernel ε x y) u v :=
    (Matrix.isDiagonalScaling_def P (gibbsTransportKernel ε x y) u v).mpr fun _ _ ↦ rfl
  have hPm : Matrix.HasMarginals P a b := (Matrix.hasMarginals_def P a b).mpr ⟨hrow, hcol⟩
  refine ⟨ha_sum, hb_sum, P, u, v, hP, hPm, hu, hv, fun u₀ hu₀ ↦
    ⟨Matrix.sinkhornStep_iterate_pos hKpos ha hb hu₀, ?_⟩⟩
  apply Matrix.tendsto_sinkhornPlan_iterate hKpos ha hP
  all_goals first | exact hPm | exact hv | exact hu₀

end Sinkhorn

end Papers.arxiv_2206_00290

end
