module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Dun, Mirian Hipolito, Chris Jermaine,
   Dimitrios Dimitriadis, Anastasios Kyrillidis, "Efficient and Light-Weight Federated Learning
   via Asynchronous Distributed Dropout", arXiv:2210.16105 (v1),
   https://arxiv.org/abs/2210.16105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16105.ActivationStability
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Rademacher Second-Layer Initialization and Initial MSE Bound (`AsyncDrop`)

This module formalizes under standard Lean axioms the Rademacher second-layer initialization
measure `secondLayerInitMeasure` and Lemma D.4 from Appendix D.2 of
arXiv:2210.16105 (v1), bounding the initial expected mean squared error
$\mathbb{E}_{\mathbf{W}_0, \mathbf{a}}[\|\mathbf{u}_0 - \mathbf{y}\|_2^2]$.

## Main declarations

* `Papers.arxiv_2210_16105.secondLayerInitMeasure`: product Rademacher measure for fixed
  second-layer weights $a_{rj} \in \{\pm \frac{1}{p \sqrt{m}}\}$.
* `Papers.arxiv_2210_16105.ae_isSecondLayerWeight_secondLayerInitMeasure`,
  `Papers.arxiv_2210_16105.integral_secondLayerInitMeasure_apply`, and
  `Papers.arxiv_2210_16105.integral_secondLayerInitMeasure_mul`: support, mean zero, and
  orthogonality of $a_{rj}$ under `secondLayerInitMeasure`.
* `Papers.arxiv_2210_16105.integral_relu_inner_sq_filterInitMeasure`: Gaussian half-moment
  identity $\mathbb{E}_{\mathbf{w}_0}[\sigma(\langle \mathbf{x}, \mathbf{w}_0 \rangle)^2] =
  \frac{1}{2} \kappa^2 \|\mathbf{x}\|_2^2$.
* `Papers.arxiv_2210_16105.integral_mseLoss_init_le` and
  `Papers.arxiv_2210_16105.integral_mseLoss_init_le_of_le_one`: Lemma D.4, proving
  $\mathbb{E}_{\mathbf{W}_0, \mathbf{a}}[\|\mathbf{u}_0 - \mathbf{y}\|_2^2] \le
  (\frac{\xi^2 \kappa^2}{2p} + C^2)n \le (p^{-1} + C^2)n$.

## Source correspondence

* Appendix D.2 (`AsyncDrop.tex`, lines 1139–1159): Lemma D.4.

## Formalization Notes

* Lemma D.4 (`\label{initial_scale}`, line 1144) writes $(p^{-1} + C^2)n$ without tracking $\xi$
  or $\kappa \le 1$; `integral_mseLoss_init_le` proves the exact bound
  $(\frac{\xi^2 \kappa^2}{2p} + C^2) n$, and `integral_mseLoss_init_le_of_le_one` specializes to
  $(p^{-1} + C^2) n$ under $|\xi| \le 1$ and $|\kappa| \le 1$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2210_16105

noncomputable section

/-- Product Rademacher initialization measure for fixed second-layer weights
$a_{rj} \in \{\pm \frac{1}{p \sqrt{m}}\}$ independently over $(r, j) \in [m] \times [p]$. -/
def secondLayerInitMeasure (m p : ℕ) : Measure (Fin m → Fin p → ℝ) :=
  (Measure.pi fun _ : Fin m × Fin p ↦ rademacherMeasure).map
    (fun s r j ↦ s (r, j) / ((p : ℝ) * Real.sqrt m))
theorem secondLayerInitMeasure_def (m p : ℕ) :
    secondLayerInitMeasure m p =
      (Measure.pi fun _ : Fin m × Fin p ↦ rademacherMeasure).map
        (fun s r j ↦ s (r, j) / ((p : ℝ) * Real.sqrt m)) := rfl

instance isProbabilityMeasure_secondLayerInitMeasure (m p : ℕ) :
    IsProbabilityMeasure (secondLayerInitMeasure m p) := by
  rw [secondLayerInitMeasure_def]; infer_instance

private lemma measurable_scaleRademacher (m p : ℕ) :
    Measurable (fun (s : Fin m × Fin p → ℝ) r j ↦ s (r, j) / ((p : ℝ) * Real.sqrt m)) :=
  measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun j ↦
    (measurable_pi_apply (r, j)).div_const _

private lemma hasLaw_eval_rademacherPi (m p : ℕ) (q : Fin m × Fin p) :
    HasLaw (fun s : Fin m × Fin p → ℝ ↦ s q) rademacherMeasure
      (Measure.pi fun _ : Fin m × Fin p ↦ rademacherMeasure) :=
  ⟨(measurable_pi_apply q).aemeasurable, (measurePreserving_eval _ q).map_eq⟩

theorem ae_isSecondLayerWeight_secondLayerInitMeasure (m p : ℕ) :
    ∀ᵐ a ∂(secondLayerInitMeasure m p), IsSecondLayerWeight a := by
  rw [secondLayerInitMeasure_def]
  have hae_coord : ∀ q : Fin m × Fin p,
      ∀ᵐ s ∂(Measure.pi fun _ : Fin m × Fin p ↦ rademacherMeasure), s q = 1 ∨ s q = -1 := fun q ↦
    ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hasLaw_eval_rademacherPi m p q).map_eq
  have hae_all : ∀ᵐ s ∂(Measure.pi fun _ : Fin m × Fin p ↦ rademacherMeasure),
      ∀ q : Fin m × Fin p, s q = 1 ∨ s q = -1 := ae_all_iff.mpr hae_coord
  have hmeas_set : MeasurableSet {a : Fin m → Fin p → ℝ | IsSecondLayerWeight a} := by
    have heq : {a : Fin m → Fin p → ℝ | IsSecondLayerWeight a} =
        ⋂ q : Fin m × Fin p,
          ({a : Fin m → Fin p → ℝ | a q.1 q.2 = 1 / ((p : ℝ) * Real.sqrt m)} ∪
            {a | a q.1 q.2 = -(1 / ((p : ℝ) * Real.sqrt m))}) := by
      ext a; simp [isSecondLayerWeight_iff, Prod.forall]
    rw [heq]
    exact MeasurableSet.iInter fun q ↦
      ((measurableSet_singleton _).preimage
        ((measurable_pi_apply q.2).comp (measurable_pi_apply q.1))).union
      ((measurableSet_singleton _).preimage
        ((measurable_pi_apply q.2).comp (measurable_pi_apply q.1)))
  rw [ae_iff,
    show {a : Fin m → Fin p → ℝ | ¬ IsSecondLayerWeight a} = {a | IsSecondLayerWeight a}ᶜ from rfl,
    Measure.map_apply (measurable_scaleRademacher m p) hmeas_set.compl]
  refine measure_mono_null (fun s hs ↦ ?_) (ae_iff.mp hae_all)
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, isSecondLayerWeight_iff,
    not_forall] at hs ⊢
  rcases hs with ⟨r, j, hrj⟩
  refine ⟨(r, j), fun hval ↦ hrj ?_⟩
  rcases hval with h1 | hneg1
  · left; simp [h1, one_div]
  · right; simp [hneg1, neg_div, one_div]

theorem integral_secondLayerInitMeasure_apply (m p : ℕ) (r : Fin m) (j : Fin p) :
    ∫ a, a r j ∂(secondLayerInitMeasure m p) = 0 := by
  rw [secondLayerInitMeasure_def]
  have hm_eval : Measurable (fun a : Fin m → Fin p → ℝ ↦ a r j) := by fun_prop
  rw [integral_map (measurable_scaleRademacher m p).aemeasurable hm_eval.aestronglyMeasurable]
  simp only [integral_div]
  rw [(hasLaw_eval_rademacherPi m p (r, j)).integral_eq]
  simp

theorem integral_secondLayerInitMeasure_mul (m p : ℕ) (r r' : Fin m) (j j' : Fin p) :
    ∫ a, a r j * a r' j' ∂(secondLayerInitMeasure m p) =
      if (r, j) = (r', j') then ((p : ℝ) ^ 2 * (m : ℝ))⁻¹ else 0 := by
  rw [secondLayerInitMeasure_def]
  have hm_eval : Measurable (fun a : Fin m → Fin p → ℝ ↦ a r j * a r' j') := by fun_prop
  rw [integral_map (measurable_scaleRademacher m p).aemeasurable hm_eval.aestronglyMeasurable]
  set P := Measure.pi fun _ : Fin m × Fin p ↦ rademacherMeasure
  by_cases hq : (r, j) = (r', j')
  · obtain ⟨hr, hj⟩ := Prod.ext_iff.mp hq
    subst hr hj
    simp only [ite_true]
    have hpull : (fun s : Fin m × Fin p → ℝ ↦
          (s (r, j) / ((p : ℝ) * Real.sqrt m)) * (s (r, j) / ((p : ℝ) * Real.sqrt m))) =
        fun s ↦ ((p : ℝ) ^ 2 * m)⁻¹ * s (r, j) ^ 2 := by
      funext s
      rw [← sq, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), div_eq_inv_mul, mul_comm]
    rw [hpull, integral_const_mul,
      show (fun s : Fin m × Fin p → ℝ ↦ s (r, j) ^ 2) =
        (fun x : ℝ ↦ x ^ 2) ∘ (fun s ↦ s (r, j)) from rfl,
      (hasLaw_eval_rademacherPi m p (r, j)).integral_comp (by fun_prop),
      integral_pow_rademacherMeasure 2]
    simp
  · simp only [hq, ite_false]
    have hindep : IndepFun (fun s : Fin m × Fin p → ℝ ↦ s (r, j))
        (fun s : Fin m × Fin p → ℝ ↦ s (r', j')) P :=
      (iIndepFun_pi (X := fun _ : Fin m × Fin p ↦ (id : ℝ → ℝ))
        fun _ ↦ aemeasurable_id).indepFun hq
    have hi1 : Integrable (fun s : Fin m × Fin p → ℝ ↦ s (r, j)) P :=
      (hasLaw_eval_rademacherPi m p (r, j)).integrable (integrable_rademacherMeasure id)
    have hi2 : Integrable (fun s : Fin m × Fin p → ℝ ↦ s (r', j')) P :=
      (hasLaw_eval_rademacherPi m p (r', j')).integrable (integrable_rademacherMeasure id)
    have hprod_id : (fun s : Fin m × Fin p → ℝ ↦
          (s (r, j) / ((p : ℝ) * Real.sqrt m)) * (s (r', j') / ((p : ℝ) * Real.sqrt m))) =
        fun s ↦ (((p : ℝ) * Real.sqrt m) ^ 2)⁻¹ * (s (r, j) * s (r', j')) := by
      funext s; ring
    rw [hprod_id, integral_const_mul,
      IndepFun.integral_fun_mul_eq_mul_integral hindep hi1.aestronglyMeasurable
        hi2.aestronglyMeasurable,
      (hasLaw_eval_rademacherPi m p (r, j)).integral_eq]
    simp

theorem integral_relu_inner_sq_filterInitMeasure {d : ℕ} (κ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ w₀, relu ⟪x, w₀⟫ ^ 2 ∂(filterInitMeasure d κ) = κ ^ 2 * ‖x‖ ^ 2 / 2 := by
  set v : ℝ≥0 := ⟨κ ^ 2 * ‖x‖ ^ 2, mul_nonneg (sq_nonneg κ) (sq_nonneg ‖x‖)⟩
  have hlaw := hasLaw_inner_filterInitMeasure κ x
  have hcont_relu : Continuous (fun t : ℝ ↦ relu t ^ 2) :=
    (continuous_id.max continuous_const).pow 2
  rw [show (fun w₀ ↦ relu ⟪x, w₀⟫ ^ 2) = (fun t ↦ relu t ^ 2) ∘ (fun w₀ ↦ ⟪x, w₀⟫) from rfl,
    hlaw.integral_comp hcont_relu.aestronglyMeasurable]
  have hint_sq : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
  have hint_relu : Integrable (fun t : ℝ ↦ relu t ^ 2) (gaussianReal 0 v) :=
    hint_sq.mono hcont_relu.aestronglyMeasurable (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
      exact relu_sq_le_sq t)
  have hneg : (gaussianReal 0 v).map (fun t : ℝ ↦ -t) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := 0) (v := v)
  have hint_neg : Integrable (fun t ↦ relu (-t) ^ 2) (gaussianReal 0 v) :=
    (integrable_map_measure hcont_relu.aestronglyMeasurable measurable_neg.aemeasurable).mp
      (by rwa [hneg])
  have hsym : ∫ t, relu (-t) ^ 2 ∂(gaussianReal 0 v) = ∫ t, relu t ^ 2 ∂(gaussianReal 0 v) := by
    calc
      ∫ t, relu (-t) ^ 2 ∂(gaussianReal 0 v)
        = ∫ t, relu t ^ 2 ∂((gaussianReal 0 v).map (fun t : ℝ ↦ -t)) := by
            rw [integral_map measurable_neg.aemeasurable hcont_relu.aestronglyMeasurable]
      _ = ∫ t, relu t ^ 2 ∂(gaussianReal 0 v) := by rw [hneg]
  have hsum : (fun t : ℝ ↦ relu t ^ 2 + relu (-t) ^ 2) = fun t ↦ t ^ 2 := by
    funext t
    rcases le_total 0 t with ht | ht
    · rw [relu_of_nonneg ht, relu_of_nonpos (neg_nonpos.mpr ht)]; ring
    · rw [relu_of_nonpos ht, relu_of_nonneg (neg_nonneg.mpr ht)]; ring
  have htwo : 2 * ∫ t, relu t ^ 2 ∂(gaussianReal 0 v) = κ ^ 2 * ‖x‖ ^ 2 := by
    calc
      2 * ∫ t, relu t ^ 2 ∂(gaussianReal 0 v)
        = (∫ t, relu t ^ 2 ∂(gaussianReal 0 v)) + ∫ t, relu (-t) ^ 2 ∂(gaussianReal 0 v) := by
            rw [hsym]; ring
      _ = ∫ t, (relu t ^ 2 + relu (-t) ^ 2) ∂(gaussianReal 0 v) :=
            (integral_add hint_relu hint_neg).symm
      _ = ∫ t, t ^ 2 ∂(gaussianReal 0 v) := by rw [hsum]
      _ = κ ^ 2 * ‖x‖ ^ 2 := by
            rw [integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero]; rfl
  linarith

private lemma integrable_inner_sq_filterInitMeasure {d : ℕ} (κ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w₀ : EuclideanSpace ℝ (Fin d) ↦ ⟪x, w₀⟫ ^ 2) (filterInitMeasure d κ) :=
  (hasLaw_inner_filterInitMeasure κ x).integrable_comp (f := fun t : ℝ ↦ t ^ 2)
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq

private lemma integrable_relu_inner_sq_filterInitMeasure {d : ℕ} (κ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w₀ : EuclideanSpace ℝ (Fin d) ↦ relu ⟪x, w₀⟫ ^ 2) (filterInitMeasure d κ) :=
  (integrable_inner_sq_filterInitMeasure κ x).mono
    (((Continuous.inner continuous_const continuous_id).max
      continuous_const).pow 2).aestronglyMeasurable
    (ae_of_all _ fun w₀ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
      exact relu_sq_le_sq _)

/-- **Lemma D.4 (`\label{initial_scale}`, exact form)**: over independent Gaussian first-layer
initialization $\mathbf{W}_0$ and Rademacher second-layer weights $\mathbf{a}$,
$\mathbb{E}_{\mathbf{W}_0, \mathbf{a}}[\|\mathbf{u}_0 - \mathbf{y}\|_2^2] \le
\left(\frac{\xi^2 \kappa^2}{2 p} + C^2\right) n$. -/
theorem integral_mseLoss_init_le {n m p d : ℕ} (ξ κ C : ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (hX : PatchedTrainingDataAssump C X y) :
    ∫ ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ),
        mseLoss ξ ω.2 X y ω.1
        ∂((weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)) ≤
      (ξ ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n := by
  set μW := weightInitMeasure m d κ
  set μa := secondLayerInitMeasure m p
  have hmse : (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
        mseLoss ξ ω.2 X y ω.1) =
      fun ω ↦ ∑ i : Fin n, (predVec ξ ω.2 X ω.1 i - y i) ^ 2 := by
    funext ω; exact mseLoss_eq_sum_sq ξ ω.2 X y ω.1
  rw [hmse]
  have hint_i : ∀ i : Fin n, Integrable
      (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
        (predVec ξ ω.2 X ω.1 i - y i) ^ 2) (μW.prod μa) := by
    intro i
    have hcont_i : Continuous (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
        (predVec ξ ω.2 X ω.1 i - y i) ^ 2) := by
      simp only [predVec_apply, scaledCnnOutput_def, cnnOutput_def, relu_def]
      refine ((continuous_const.mul (continuous_finsetSum Finset.univ fun r _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦ ?_)).sub continuous_const).pow 2
      have ha_rj : Continuous (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
          ω.2 r j) :=
        (continuous_apply j : Continuous fun f : Fin p → ℝ ↦ f j).comp
          ((continuous_apply r : Continuous fun g : Fin m → Fin p → ℝ ↦ g r).comp continuous_snd)
      have hact : Continuous (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
          max ⟪X i j, ω.1 r⟫ 0) :=
        (Continuous.inner continuous_const ((continuous_apply r).comp continuous_fst)).max
          continuous_const
      exact ha_rj.mul hact
    set ccoef : ℝ := 2 * (ξ ^ 2 * (m * p : ℝ) * ((p : ℝ) ^ 2 * m)⁻¹)
    have hdom_sq : ∀ (r : Fin m) (j : Fin p), Integrable
        (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
          ccoef * ⟪X i j, ω.1 r⟫ ^ 2)
        (μW.prod μa) := fun r j ↦ by
      have hinner_int : Integrable (fun W₀ : Fin m → EuclideanSpace ℝ (Fin d) ↦
          ⟪X i j, W₀ r⟫ ^ 2) μW :=
        integrable_eval_weightInitMeasure κ r (integrable_inner_sq_filterInitMeasure κ (X i j))
      exact (hinner_int.comp_fst μa).const_mul ccoef
    have hae_μ : ∀ᵐ ω ∂(μW.prod μa), IsSecondLayerWeight ω.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_isSecondLayerWeight_secondLayerInitMeasure m p)
    have hdom_sum : Integrable (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
        (∑ r : Fin m, ∑ j : Fin p, ccoef * ⟪X i j, ω.1 r⟫ ^ 2) + 2 * (y i) ^ 2)
        (μW.prod μa) :=
      (integrable_finsetSum Finset.univ fun r _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hdom_sq r j).add (integrable_const _)
    refine hdom_sum.mono hcont_i.aestronglyMeasurable ?_
    filter_upwards [hae_μ] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (add_nonneg
      (Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity) (by positivity))]
    have hpred : (predVec ξ ω.2 X ω.1 i) ^ 2 ≤ ∑ r : Fin m, ∑ j : Fin p,
        (ξ ^ 2 * (m * p : ℝ) * ((p : ℝ) ^ 2 * m)⁻¹) * ⟪X i j, ω.1 r⟫ ^ 2 := by
      have hsq_u : (predVec ξ ω.2 X ω.1 i) ^ 2 =
          ξ ^ 2 * (∑ q : Fin m × Fin p, ω.2 q.1 q.2 * relu ⟪X i q.2, ω.1 q.1⟫) ^ 2 := by
        simp [predVec_apply, scaledCnnOutput_def, cnnOutput_def, Fintype.sum_prod_type, mul_pow]
      have hcs : (∑ q : Fin m × Fin p, ω.2 q.1 q.2 * relu ⟪X i q.2, ω.1 q.1⟫) ^ 2 ≤
          ((Finset.univ : Finset (Fin m × Fin p)).card : ℝ) *
            ∑ q : Fin m × Fin p, (ω.2 q.1 q.2 * relu ⟪X i q.2, ω.1 q.1⟫) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      rw [hsq_u]
      calc
        ξ ^ 2 * (∑ q : Fin m × Fin p, ω.2 q.1 q.2 * relu ⟪X i q.2, ω.1 q.1⟫) ^ 2
          ≤ ξ ^ 2 * ((m * p : ℝ) *
              ∑ q : Fin m × Fin p, (ω.2 q.1 q.2 * relu ⟪X i q.2, ω.1 q.1⟫) ^ 2) := by
              gcongr; simpa [Fintype.card_prod] using hcs
        _ = ∑ q : Fin m × Fin p,
              ξ ^ 2 * (m * p : ℝ) * ((ω.2 q.1 q.2) ^ 2 * (relu ⟪X i q.2, ω.1 q.1⟫) ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun q _ ↦ by ring
        _ ≤ ∑ q : Fin m × Fin p,
              ξ ^ 2 * (m * p : ℝ) * (((p : ℝ) ^ 2 * m)⁻¹ * ⟪X i q.2, ω.1 q.1⟫ ^ 2) := by
              refine Finset.sum_le_sum fun q _ ↦ ?_
              rw [hω.sq_eq q.1 q.2, one_div]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (relu_sq_le_sq _) (inv_nonneg.mpr (by positivity)))
                (by positivity)
        _ = ∑ r : Fin m, ∑ j : Fin p,
              (ξ ^ 2 * (m * p : ℝ) * ((p : ℝ) ^ 2 * m)⁻¹) * ⟪X i j, ω.1 r⟫ ^ 2 := by
              rw [Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    calc
      (predVec ξ ω.2 X ω.1 i - y i) ^ 2 ≤ 2 * (predVec ξ ω.2 X ω.1 i) ^ 2 + 2 * (y i) ^ 2 := by
        nlinarith [sq_nonneg (predVec ξ ω.2 X ω.1 i + y i)]
      _ ≤ (∑ r : Fin m, ∑ j : Fin p, ccoef * ⟪X i j, ω.1 r⟫ ^ 2) + 2 * (y i) ^ 2 := by
        have h2 : 2 * (predVec ξ ω.2 X ω.1 i) ^ 2 ≤
            2 * ∑ r : Fin m, ∑ j : Fin p,
              (ξ ^ 2 * (m * p : ℝ) * ((p : ℝ) ^ 2 * m)⁻¹) * ⟪X i j, ω.1 r⟫ ^ 2 :=
          mul_le_mul_of_nonneg_left hpred zero_le_two
        have hsum2 : 2 * ∑ r : Fin m, ∑ j : Fin p,
              (ξ ^ 2 * (m * p : ℝ) * ((p : ℝ) ^ 2 * m)⁻¹) * ⟪X i j, ω.1 r⟫ ^ 2 =
            ∑ r : Fin m, ∑ j : Fin p, ccoef * ⟪X i j, ω.1 r⟫ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp [ccoef]; ring
        linarith
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  have hterm : ∀ i : Fin n,
      ∫ ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ),
        (predVec ξ ω.2 X ω.1 i - y i) ^ 2 ∂(μW.prod μa) ≤ ξ ^ 2 * κ ^ 2 / (2 * p) + C ^ 2 := by
    intro i
    rw [integral_prod _ (hint_i i)]
    have hinner : ∀ W₀ : Fin m → EuclideanSpace ℝ (Fin d),
        ∫ a, (predVec ξ a X W₀ i - y i) ^ 2 ∂μa =
          ξ ^ 2 * ((p : ℝ) ^ 2 * m)⁻¹ * ∑ r : Fin m, ∑ j : Fin p, relu ⟪X i j, W₀ r⟫ ^ 2 +
            (y i) ^ 2 := by
      intro W₀
      set f : Fin m × Fin p → ℝ := fun q ↦ relu ⟪X i q.2, W₀ q.1⟫
      have hpred_eq : ∀ a : Fin m → Fin p → ℝ,
          (predVec ξ a X W₀ i - y i) ^ 2 =
            (ξ ^ 2 * (∑ q : Fin m × Fin p, ∑ q' : Fin m × Fin p,
              a q.1 q.2 * a q'.1 q'.2 * (f q * f q')) -
            2 * ξ * y i * (∑ q : Fin m × Fin p, a q.1 q.2 * f q)) + (y i) ^ 2 := by
        intro a
        have hu : predVec ξ a X W₀ i = ξ * ∑ q : Fin m × Fin p, a q.1 q.2 * f q := by
          simp [predVec_apply, scaledCnnOutput_def, cnnOutput_def, f, Fintype.sum_prod_type]
        rw [hu, sub_sq, mul_pow, sq (∑ q : Fin m × Fin p, a q.1 q.2 * f q)]
        have hprod : (∑ q : Fin m × Fin p, a q.1 q.2 * f q) *
            (∑ q' : Fin m × Fin p, a q'.1 q'.2 * f q') =
            ∑ q : Fin m × Fin p, ∑ q' : Fin m × Fin p,
              a q.1 q.2 * a q'.1 q'.2 * (f q * f q') := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q' _ ↦ by ring
        rw [hprod]; ring
      have hint_mul : ∀ q q' : Fin m × Fin p,
          Integrable (fun a : Fin m → Fin p → ℝ ↦ a q.1 q.2 * a q'.1 q'.2 * (f q * f q')) μa := by
        intro q q'
        have hm_q : Measurable (fun a : Fin m → Fin p → ℝ ↦
            a q.1 q.2 * a q'.1 q'.2 * (f q * f q')) := by fun_prop
        refine Integrable.of_mem_Icc
          (-(((p : ℝ) ^ 2 * m)⁻¹ * |f q * f q'|)) (((p : ℝ) ^ 2 * m)⁻¹ * |f q * f q'|)
          hm_q.aemeasurable ?_
        filter_upwards [ae_isSecondLayerWeight_secondLayerInitMeasure m p] with a ha
        have hb1 : |a q.1 q.2 * a q'.1 q'.2 * (f q * f q')| ≤
            ((p : ℝ) ^ 2 * m)⁻¹ * |f q * f q'| := by
          rw [abs_mul, abs_mul, ha.abs_eq q.1 q.2, ha.abs_eq q'.1 q'.2]
          have heq : (1 / ((p : ℝ) * Real.sqrt m)) * (1 / ((p : ℝ) * Real.sqrt m)) =
              ((p : ℝ) ^ 2 * m)⁻¹ := by
            rw [div_mul_div_comm, one_mul, ← sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), one_div]
          rw [heq]
        exact abs_le.mp hb1
      have hint_lin : ∀ q : Fin m × Fin p,
          Integrable (fun a : Fin m → Fin p → ℝ ↦ a q.1 q.2 * f q) μa := by
        intro q
        have hm_q : Measurable (fun a : Fin m → Fin p → ℝ ↦ a q.1 q.2 * f q) := by fun_prop
        refine Integrable.of_mem_Icc (-((p : ℝ) * Real.sqrt m)⁻¹ * |f q|)
          (((p : ℝ) * Real.sqrt m)⁻¹ * |f q|) hm_q.aemeasurable ?_
        filter_upwards [ae_isSecondLayerWeight_secondLayerInitMeasure m p] with a ha
        have hb : |a q.1 q.2 * f q| ≤ ((p : ℝ) * Real.sqrt m)⁻¹ * |f q| := by
          rw [abs_mul, ha.abs_eq q.1 q.2, one_div]
        simpa [neg_mul] using abs_le.mp hb
      have hsq_int : Integrable (fun a : Fin m → Fin p → ℝ ↦
          ξ ^ 2 * ∑ q : Fin m × Fin p, ∑ q' : Fin m × Fin p,
            a q.1 q.2 * a q'.1 q'.2 * (f q * f q')) μa :=
        (integrable_finsetSum Finset.univ fun q _ ↦
          integrable_finsetSum Finset.univ fun q' _ ↦ hint_mul q q').const_mul _
      have hlin_int : Integrable (fun a : Fin m → Fin p → ℝ ↦
          2 * ξ * y i * ∑ q : Fin m × Fin p, a q.1 q.2 * f q) μa :=
        (integrable_finsetSum Finset.univ fun q _ ↦ hint_lin q).const_mul _
      have hsum_lin : ∑ q : Fin m × Fin p, ∫ a, a q.1 q.2 * f q ∂μa = 0 := by
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [integral_mul_const, integral_secondLayerInitMeasure_apply, zero_mul]
      have hsum_mul : ∑ q : Fin m × Fin p, ∑ q' : Fin m × Fin p,
            ∫ a, a q.1 q.2 * a q'.1 q'.2 * (f q * f q') ∂μa =
          ((p : ℝ) ^ 2 * m)⁻¹ * ∑ r : Fin m, ∑ j : Fin p, relu ⟪X i j, W₀ r⟫ ^ 2 := by
        have hterm_q : ∀ q : Fin m × Fin p, ∑ q' : Fin m × Fin p,
            ∫ a, a q.1 q.2 * a q'.1 q'.2 * (f q * f q') ∂μa = ((p : ℝ) ^ 2 * m)⁻¹ * (f q) ^ 2 := by
          intro q
          have h1 : ∀ q' : Fin m × Fin p,
              ∫ a, a q.1 q.2 * a q'.1 q'.2 * (f q * f q') ∂μa =
                if q = q' then ((p : ℝ) ^ 2 * m)⁻¹ * (f q) ^ 2 else 0 := by
            intro q'
            rw [integral_mul_const, integral_secondLayerInitMeasure_mul]
            split_ifs with h
            · have hqq' : q = q' := Prod.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2
              rw [hqq']; ring
            · simp
          simp_rw [h1]; simp
        simp_rw [hterm_q, ← Finset.mul_sum, Fintype.sum_prod_type]
        rfl
      calc
        ∫ a, (predVec ξ a X W₀ i - y i) ^ 2 ∂μa
          = ∫ a, ((ξ ^ 2 * (∑ q : Fin m × Fin p, ∑ q' : Fin m × Fin p,
              a q.1 q.2 * a q'.1 q'.2 * (f q * f q')) -
            2 * ξ * y i * (∑ q : Fin m × Fin p, a q.1 q.2 * f q)) + (y i) ^ 2) ∂μa := by
              simp_rw [hpred_eq]
        _ = (∫ a, (ξ ^ 2 * (∑ q : Fin m × Fin p, ∑ q' : Fin m × Fin p,
              a q.1 q.2 * a q'.1 q'.2 * (f q * f q')) -
            2 * ξ * y i * (∑ q : Fin m × Fin p, a q.1 q.2 * f q)) ∂μa) +
            ∫ _a, (y i) ^ 2 ∂μa :=
              integral_add (hsq_int.sub hlin_int) (integrable_const _)
        _ = ((∫ a, ξ ^ 2 * (∑ q : Fin m × Fin p, ∑ q' : Fin m × Fin p,
              a q.1 q.2 * a q'.1 q'.2 * (f q * f q')) ∂μa) -
            ∫ a, 2 * ξ * y i * (∑ q : Fin m × Fin p, a q.1 q.2 * f q) ∂μa) + (y i) ^ 2 := by
              rw [integral_sub hsq_int hlin_int, integral_const, smul_eq_mul, probReal_univ,
                one_mul]
        _ = ξ ^ 2 * (∑ q : Fin m × Fin p, ∑ q' : Fin m × Fin p,
              ∫ a, a q.1 q.2 * a q'.1 q'.2 * (f q * f q') ∂μa) -
            2 * ξ * y i * (∑ q : Fin m × Fin p, ∫ a, a q.1 q.2 * f q ∂μa) + (y i) ^ 2 := by
              rw [integral_const_mul, integral_const_mul,
                integral_finsetSum Finset.univ fun q _ ↦
                  integrable_finsetSum Finset.univ fun q' _ ↦ hint_mul q q',
                integral_finsetSum Finset.univ fun q _ ↦ hint_lin q]
              simp_rw [integral_finsetSum Finset.univ fun q' _ ↦ hint_mul _ q']
        _ = ξ ^ 2 * ((p : ℝ) ^ 2 * m)⁻¹ * ∑ r : Fin m, ∑ j : Fin p, relu ⟪X i j, W₀ r⟫ ^ 2 +
              (y i) ^ 2 := by
              rw [hsum_lin, hsum_mul]; ring
    simp_rw [hinner]
    have hint_relu : ∀ (r : Fin m) (j : Fin p),
        Integrable (fun W₀ : Fin m → EuclideanSpace ℝ (Fin d) ↦ relu ⟪X i j, W₀ r⟫ ^ 2) μW :=
      fun r j ↦ integrable_eval_weightInitMeasure κ r
        (integrable_relu_inner_sq_filterInitMeasure κ (X i j))
    rw [integral_add ((integrable_finsetSum Finset.univ fun r _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_relu r j).const_mul _)
      (integrable_const _), integral_const_mul,
      integral_finsetSum Finset.univ fun r _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_relu r j]
    have hsum_r : ∑ r : Fin m, ∫ W₀, ∑ j : Fin p, relu ⟪X i j, W₀ r⟫ ^ 2 ∂μW ≤
        m * p * (κ ^ 2 / 2) := by
      have hterm_rj : ∀ r : Fin m,
          ∫ W₀, ∑ j : Fin p, relu ⟪X i j, W₀ r⟫ ^ 2 ∂μW ≤ p * (κ ^ 2 / 2) := by
        intro r
        rw [integral_finsetSum Finset.univ fun j _ ↦ hint_relu r j]
        calc
          ∑ j : Fin p, ∫ W₀, relu ⟪X i j, W₀ r⟫ ^ 2 ∂μW
            = ∑ j : Fin p, κ ^ 2 * ‖X i j‖ ^ 2 / 2 := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hc : AEStronglyMeasurable
                    (fun w₀ : EuclideanSpace ℝ (Fin d) ↦ relu ⟪X i j, w₀⟫ ^ 2)
                    (filterInitMeasure d κ) :=
                  (((Continuous.inner continuous_const continuous_id).max
                    continuous_const).pow 2).aestronglyMeasurable
                rw [integral_eval_weightInitMeasure κ r hc,
                  integral_relu_inner_sq_filterInitMeasure]
          _ ≤ ∑ _j : Fin p, (κ ^ 2 / 2) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have hnsq : ‖X i j‖ ^ 2 ≤ 1 := by
                  simpa using pow_le_pow_left₀ (norm_nonneg _) (hX.patch_norm_le_one i j) 2
                nlinarith [sq_nonneg κ]
          _ = p * (κ ^ 2 / 2) := by simp
      calc
        ∑ r : Fin m, ∫ W₀, ∑ j : Fin p, relu ⟪X i j, W₀ r⟫ ^ 2 ∂μW
          ≤ ∑ _r : Fin m, (p * (κ ^ 2 / 2)) := Finset.sum_le_sum fun r _ ↦ hterm_rj r
        _ = m * p * (κ ^ 2 / 2) := by simp; ring
    have hyi : (y i) ^ 2 ≤ C ^ 2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg (y i)) (hX.label_bound i) 2
    have hm_bound :
        ξ ^ 2 * ((p : ℝ) ^ 2 * m)⁻¹ * (m * p * (κ ^ 2 / 2)) ≤ ξ ^ 2 * κ ^ 2 / (2 * p) := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp only [CharP.cast_eq_zero, mul_zero, inv_zero, zero_mul]; positivity
      rcases Nat.eq_zero_or_pos p with rfl | hppos
      · simp
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
      exact le_of_eq (by field_simp [hm_ne, hp_ne])
    have hconst : ∫ _W₀, (y i) ^ 2 ∂μW = (y i) ^ 2 := by
      simp [integral_const, smul_eq_mul, probReal_univ]
    rw [hconst]
    have hstep1 : ξ ^ 2 * ((p : ℝ) ^ 2 * m)⁻¹ *
          ∑ r : Fin m, ∫ W₀, ∑ j : Fin p, relu ⟪X i j, W₀ r⟫ ^ 2 ∂μW ≤
        ξ ^ 2 * ((p : ℝ) ^ 2 * m)⁻¹ * (m * p * (κ ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hsum_r (by positivity)
    linarith
  calc
    ∑ i : Fin n, ∫ ω, (predVec ξ ω.2 X ω.1 i - y i) ^ 2 ∂(μW.prod μa)
      ≤ ∑ _i : Fin n, (ξ ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (ξ ^ 2 * κ ^ 2 / (2 * p) + C ^ 2) * n := by simp; ring

/-- Specialization of Lemma D.4 under $| \xi | \le 1$ and $| \kappa | \le 1$:
$\mathbb{E}_{\mathbf{W}_0, \mathbf{a}}[\|\mathbf{u}_0 - \mathbf{y}\|_2^2] \le (p^{-1} + C^2) n$. -/
theorem integral_mseLoss_init_le_of_le_one {n m p d : ℕ} {ξ κ C : ℝ}
    (hξ : |ξ| ≤ 1) (hκ : |κ| ≤ 1)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (hX : PatchedTrainingDataAssump C X y) :
    ∫ ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ),
        mseLoss ξ ω.2 X y ω.1
        ∂((weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)) ≤
      ((p : ℝ)⁻¹ + C ^ 2) * n := by
  refine (integral_mseLoss_init_le ξ κ C X y hX).trans ?_
  have hξsq : ξ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg ξ) hξ 2
  have hκsq : κ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg κ) hκ 2
  have hprod : ξ ^ 2 * κ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ξ, sq_nonneg κ]
  have hp_le : ξ ^ 2 * κ ^ 2 / (2 * p) ≤ (p : ℝ)⁻¹ := by
    rcases Nat.eq_zero_or_pos p with rfl | hppos
    · simp
    calc
      ξ ^ 2 * κ ^ 2 / (2 * p) ≤ 1 / (2 * p) := div_le_div_of_nonneg_right hprod (by positivity)
      _ ≤ (p : ℝ)⁻¹ := by rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]; linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end

end Papers.arxiv_2210_16105
