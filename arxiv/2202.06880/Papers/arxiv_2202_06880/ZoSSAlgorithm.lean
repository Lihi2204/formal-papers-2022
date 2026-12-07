module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos E. Nikolakakis, Farzin
   Haddadpour, Dionysios S. Kalogerias, Amin Karbasi, "Black-Box Generalization: Stability of
   Zeroth-Order Learning", arXiv:2202.06880 (v1), https://arxiv.org/abs/2202.06880. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.FirstOrder.Generalization.Recurrence
public import PaperLib.Optimization.FirstOrder.Generalization.Stability
public import PaperLib.Probability.Moments.GaussianDirectional
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.UniformSampling

/-!
# Zeroth-Order Stochastic Search (ZoSS) Algorithm and Growth Recursion

Foundational definitions, variance-reduction estimates, single-step growth recursions, stopping-time
conditioning, and tower-law stability unrolling for the single-query Zeroth-Order Stochastic Search
(ZoSS) algorithm on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- **Risk functionals & dimension factor**: `gammaKd`, `populationRisk`, `empiricalRisk`,
  `generalizationError`, `differInOneEntry`, and `norm_grad_le_of_lipschitz`.
- **ZoSS smoothed directional oracle & iterates**: `zossDir`, `zossStep`, `zossIterate`,
  `continuous_zossStep`, and `measurable_zossStep`.
- **Taylor remainder & variance reduction (Lemma 1)**: `norm_zossDir_sub_directionalEstimator_le`
  and `lemma1_variance_reduction_zero_mean`.
- **Iterate integrability & growth recursion (Lemma 2)**: `integrable_zossIterate_norm_sub`,
  `lemma2_zoss_growth_recursion_same`, `lemma2_zoss_growth_recursion_same_convex`, and
  `lemma2_zoss_growth_recursion_diff`.
- **Stopping time, good event, & conditional recurrence bridge**: `firstHitTime`, `eventDeltaZero`,
  `zossIterate_eq_on_eventDeltaZero`, `prob_eventDeltaZero_eq`, `prob_compl_eventDeltaZero_le`,
  `cond_zossIterate_norm_sub_le`, and `zossTrajectoryMeasure`.

## Source correspondence

Formalizes Section 2, Lemma 1, Lemma 2, Definition 1, and the
conditional stability recurrence (Lemma 3 / `\eqref{eq:Recur_sol_R}` and Appendix
) of Nikolakakis, Haddadpour, Kalogerias, and Karbasi,
*Black-Box Generalization: Stability of Zeroth-Order Learning* (`arXiv:2202.06880v2`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology PaperLib
open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2202_06880

/-! ### Section 1: Risk Functionals, Datasets, and Dimension Factor $\Gamma_K^d$ -/

section RiskAndDatasets

/-- Dimension-and-query factor `Γ_K^d = √((3 * d - 1) / K) + 1` for `K`-point ZoSS updates in
dimension `d`. -/
def gammaKd (d K : ℕ) : ℝ := Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) + 1

/-- Defining equation for `gammaKd`. -/
theorem gammaKd_def (d K : ℕ) : gammaKd d K = Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) + 1 := rfl

/-- Evaluation of `gammaKd`. -/
@[simp, grind =]
theorem gammaKd_apply (d K : ℕ) : gammaKd d K = Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) + 1 := rfl

/-- The dimension factor satisfies `1 ≤ gammaKd d K` for all `d, K : ℕ`. -/
theorem one_le_gammaKd (d K : ℕ) : 1 ≤ gammaKd d K := by
  rw [gammaKd_apply]; linarith [Real.sqrt_nonneg ((3 * (d : ℝ) - 1) / (K : ℝ))]

/-- Population risk `∫ z, f w z ∂D` of parameter `w` under data distribution `D`. -/
def populationRisk {Z E : Type*} [MeasurableSpace Z] (D : Measure Z) (f : E → Z → ℝ) (w : E) : ℝ :=
  Optimization.populationRisk D (fun z w' ↦ f w' z) w

/-- Defining equation for `populationRisk`. -/
theorem populationRisk_def {Z E : Type*} [MeasurableSpace Z] (D : Measure Z) (f : E → Z → ℝ)
    (w : E) : populationRisk D f w = Optimization.populationRisk D (fun z w' ↦ f w' z) w := rfl

/-- Evaluation of `populationRisk`. -/
@[simp, grind =]
theorem populationRisk_apply {Z E : Type*} [MeasurableSpace Z] (D : Measure Z) (f : E → Z → ℝ)
    (w : E) : populationRisk D f w = ∫ z, f w z ∂D := rfl

/-- Empirical risk `(1 / n) * ∑ i, f w (S i)` of parameter `w` on dataset `S : Fin n → Z`. -/
def empiricalRisk {n : ℕ} {Z E : Type*} (f : E → Z → ℝ) (S : Fin n → Z) (w : E) : ℝ :=
  Optimization.empiricalRisk (fun z w' ↦ f w' z) S w

/-- Defining equation for `empiricalRisk`. -/
theorem empiricalRisk_def {n : ℕ} {Z E : Type*} (f : E → Z → ℝ) (S : Fin n → Z) (w : E) :
    empiricalRisk f S w = Optimization.empiricalRisk (fun z w' ↦ f w' z) S w := rfl

/-- Evaluation of `empiricalRisk`. -/
@[simp, grind =]
theorem empiricalRisk_apply {n : ℕ} {Z E : Type*} (f : E → Z → ℝ) (S : Fin n → Z) (w : E) :
    empiricalRisk f S w = (1 / (n : ℝ)) * ∑ i : Fin n, f w (S i) := rfl

/-- Expected generalization error `∫ ω, populationRisk D f (W ω) - empiricalRisk f (S ω) (W ω) ∂P`
of a randomized learning trajectory output `W` trained on `S`. -/
def generalizationError {Ω Z E : Type*} {n : ℕ} [MeasurableSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) (D : Measure Z) (f : E → Z → ℝ) (S : Ω → Fin n → Z) (W : Ω → E) : ℝ :=
  ∫ ω, populationRisk D f (W ω) - empiricalRisk f (S ω) (W ω) ∂P

/-- Defining equation for `generalizationError`. -/
theorem generalizationError_def {Ω Z E : Type*} {n : ℕ} [MeasurableSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) (D : Measure Z) (f : E → Z → ℝ) (S : Ω → Fin n → Z) (W : Ω → E) :
    generalizationError P D f S W =
      ∫ ω, populationRisk D f (W ω) - empiricalRisk f (S ω) (W ω) ∂P := rfl

/-- Evaluation of `generalizationError`. -/
@[simp, grind =]
theorem generalizationError_apply {Ω Z E : Type*} {n : ℕ} [MeasurableSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) (D : Measure Z) (f : E → Z → ℝ) (S : Ω → Fin n → Z) (W : Ω → E) :
    generalizationError P D f S W =
      ∫ ω, populationRisk D f (W ω) - empiricalRisk f (S ω) (W ω) ∂P := rfl

/-- Two datasets `S, S' : Fin n → Z` agree outside coordinate `iStar`. -/
def differInOneEntry {n : ℕ} {Z : Type*} (S S' : Fin n → Z) (iStar : Fin n) : Prop :=
  ∀ i : Fin n, i ≠ iStar → S i = S' i

/-- Defining condition for `differInOneEntry`. -/
theorem differInOneEntry_def {n : ℕ} {Z : Type*} (S S' : Fin n → Z) (iStar : Fin n) :
    differInOneEntry S S' iStar = ∀ i : Fin n, i ≠ iStar → S i = S' i := rfl

/-- Characterization of `differInOneEntry`. -/
@[simp, grind =]
theorem differInOneEntry_iff {n : ℕ} {Z : Type*} (S S' : Fin n → Z) (iStar : Fin n) :
    differInOneEntry S S' iStar ↔ ∀ i : Fin n, i ≠ iStar → S i = S' i := Iff.rfl

/-- Replacing coordinate `iStar` of `S` via `Optimization.replaceCoord` yields a dataset
agreeing with `S` away from `iStar`. -/
theorem differInOneEntry_replaceCoord {n : ℕ} {Z : Type*} (S : Fin n → Z) (iStar : Fin n) (z : Z) :
    differInOneEntry S (Optimization.replaceCoord S iStar z) iStar := fun i hi ↦ by
  simp [Optimization.replaceCoord_apply, Function.update_of_ne hi]

/-- Symmetry of `differInOneEntry`. -/
theorem differInOneEntry.symm {n : ℕ} {Z : Type*} {S S' : Fin n → Z} {iStar : Fin n}
    (h : differInOneEntry S S' iStar) : differInOneEntry S' S iStar := fun i hi ↦ (h i hi).symm

/-- If `h : E → ℝ` is globally `L`-Lipschitz (`0 ≤ L`) and Fréchet differentiable at `w` with
Riesz gradient `g`, then `‖g‖ ≤ L`. -/
theorem norm_grad_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} {g w : E} {L : ℝ} (hL_nn : 0 ≤ L)
    (hL : ∀ x y : E, |h x - h y| ≤ L * ‖x - y‖) (hg : HasFDerivAt h (innerSL ℝ g) w) :
    ‖g‖ ≤ L := by
  by_cases hg0 : g = 0
  · simp [hg0, hL_nn]
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg0
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1
      (Asymptotics.isLittleO_iff.1 hg.isLittleO hε)
    set t : ℝ := min (δ / (2 * ‖g‖)) 1
    have ht_pos : 0 < t := lt_min (div_pos hδ_pos (by positivity)) zero_lt_one
    have hdist : dist (w + t • g) w < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      linarith [(mul_le_mul_of_nonneg_right (min_le_left _ 1) hg_pos.le).trans_eq
        (by field_simp : (δ / (2 * ‖g‖)) * ‖g‖ = δ / 2)]
    have hrem := hδ hdist
    rw [add_sub_cancel_left, innerSL_apply_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, Real.norm_eq_abs, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hrem
    have hlip := hL (w + t • g) w
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hlip
    have htri : t * ‖g‖ ^ 2 ≤ (L + ε) * (t * ‖g‖) := by
      linarith [neg_abs_le (h (w + t • g) - h w - t * ‖g‖ ^ 2), le_abs_self (h (w + t • g) - h w)]
    exact le_of_mul_le_mul_right
      (by linarith [show ‖g‖ * (t * ‖g‖) = t * ‖g‖ ^ 2 by ring]) (mul_pos ht_pos hg_pos)

end RiskAndDatasets

/-! ### Section 2: ZoSS Smoothed Directional Approximation and Update Rule -/

section ZoSSUpdates

/-- `K`-point ZoSS forward-difference directional gradient approximation of `f (·, z)` at `w`
with smoothing scale `μ_sm` and perturbation directions `u : Fin K → EuclideanSpace ℝ (Fin d)`. -/
def zossDir {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (K : ℕ) (μ_sm : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : Z) (u : Fin K → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (K : ℝ)) • ∑ k : Fin K, ((f (w + μ_sm • u k) z - f w z) / μ_sm) • u k

/-- Defining equation for `zossDir`. -/
theorem zossDir_def {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (K : ℕ)
    (μ_sm : ℝ) (w : EuclideanSpace ℝ (Fin d)) (z : Z) (u : Fin K → EuclideanSpace ℝ (Fin d)) :
    zossDir f K μ_sm w z u =
      (1 / (K : ℝ)) • ∑ k : Fin K, ((f (w + μ_sm • u k) z - f w z) / μ_sm) • u k := rfl

/-- Evaluation of `zossDir`. -/
@[simp, grind =]
theorem zossDir_apply {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (K : ℕ)
    (μ_sm : ℝ) (w : EuclideanSpace ℝ (Fin d)) (z : Z) (u : Fin K → EuclideanSpace ℝ (Fin d)) :
    zossDir f K μ_sm w z u =
      (1 / (K : ℝ)) • ∑ k : Fin K, ((f (w + μ_sm • u k) z - f w z) / μ_sm) • u k := rfl

/-- Single-query ZoSS parameter update `w - α • zossDir f K μ_sm w z u`. -/
def zossStep {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (K : ℕ) (μ_sm α : ℝ)
    (z : Z) (u : Fin K → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := w - α • zossDir f K μ_sm w z u

/-- Defining equation for `zossStep`. -/
theorem zossStep_def {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (K : ℕ)
    (μ_sm α : ℝ) (z : Z) (u : Fin K → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    zossStep f K μ_sm α z u w = w - α • zossDir f K μ_sm w z u := rfl

/-- Evaluation of `zossStep`. -/
@[simp, grind =]
theorem zossStep_apply {d : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (K : ℕ)
    (μ_sm α : ℝ) (z : Z) (u : Fin K → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    zossStep f K μ_sm α z u w = w - α • zossDir f K μ_sm w z u := rfl

/-- Continuity of `w ↦ zossStep f K μ_sm α z u w` when `w ↦ f w z` is continuous. -/
theorem continuous_zossStep {d K : ℕ} {Z : Type*} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (μ_sm α : ℝ) (z : Z) (u : Fin K → EuclideanSpace ℝ (Fin d))
    (hf : Continuous fun w ↦ f w z) : Continuous (zossStep f K μ_sm α z u) := by
  have hrew : zossStep f K μ_sm α z u = fun w ↦
      w - α • ((1 / (K : ℝ)) • ∑ k : Fin K, ((f (w + μ_sm • u k) z - f w z) / μ_sm) • u k) :=
    rfl
  rw [hrew]; fun_prop

/-- Joint measurability of `(w, z, u) ↦ zossStep f K μ_sm α z u w` when `f` is jointly
measurable. -/
theorem measurable_zossStep {d K : ℕ} {Z : Type*} [MeasurableSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} (hf : Measurable (Function.uncurry f)) (μ_sm α : ℝ) :
    Measurable
      (fun p : (EuclideanSpace ℝ (Fin d) × Z) × (Fin K → EuclideanSpace ℝ (Fin d)) ↦
        zossStep f K μ_sm α p.1.2 p.2 p.1.1) := by
  simp only [zossStep_apply, zossDir_apply]
  have hw := measurable_fst.comp (measurable_fst :
    Measurable fun p : (EuclideanSpace ℝ (Fin d) × Z) × (Fin K → EuclideanSpace ℝ (Fin d)) ↦ p.1)
  have hz := measurable_snd.comp (measurable_fst :
    Measurable fun p : (EuclideanSpace ℝ (Fin d) × Z) × (Fin K → EuclideanSpace ℝ (Fin d)) ↦ p.1)
  have hsum : Measurable
      (fun p : (EuclideanSpace ℝ (Fin d) × Z) × (Fin K → EuclideanSpace ℝ (Fin d)) ↦
        ∑ k : Fin K, ((f (p.1.1 + μ_sm • p.2 k) p.1.2 - f p.1.1 p.1.2) / μ_sm) • p.2 k) := by
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have huk := (measurable_pi_apply k).comp (measurable_snd :
      Measurable fun p : (EuclideanSpace ℝ (Fin d) × Z) × (Fin K → EuclideanSpace ℝ (Fin d)) ↦ p.2)
    exact (((hf.comp ((hw.add (huk.const_smul μ_sm)).prodMk hz)).sub
      (hf.comp measurable_fst)).div_const μ_sm).smul huk
  exact hw.sub ((hsum.const_smul (1 / (K : ℝ))).const_smul α)

/-- Measurability of `ω ↦ zossStep f K μ_sm α (z ω) (u ω) (w ω)` for measurable `z, u, w`. -/
theorem measurable_zossStep_comp {d K : ℕ} {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} (hf : Measurable (Function.uncurry f)) (μ_sm α : ℝ)
    {z : Ω → Z} (hz : Measurable z) {u : Ω → Fin K → EuclideanSpace ℝ (Fin d)} (hu : Measurable u)
    {w : Ω → EuclideanSpace ℝ (Fin d)} (hw : Measurable w) :
    Measurable (fun ω ↦ zossStep f K μ_sm α (z ω) (u ω) (w ω)) :=
  (measurable_zossStep hf μ_sm α).comp ((hw.prodMk hz).prodMk hu)

/-- Trajectory of single-query ZoSS iterates initialized at `w₀` with stepsizes `α`, dataset `S`,
sampled indices `idx`, and Gaussian direction draws `u`. -/
def zossIterate {d n : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (K : ℕ) (μ_sm : ℝ)
    (α : ℕ → ℝ) (S : Fin n → Z) (w₀ : EuclideanSpace ℝ (Fin d)) (idx : ℕ → Fin n)
    (u : ℕ → Fin K → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | t + 1 => zossStep f K μ_sm (α (t + 1)) (S (idx (t + 1))) (u (t + 1))
      (zossIterate f K μ_sm α S w₀ idx u t)

/-- Base case `t = 0` of `zossIterate`. -/
@[simp]
theorem zossIterate_zero {d n : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (K : ℕ)
    (μ_sm : ℝ) (α : ℕ → ℝ) (S : Fin n → Z) (w₀ : EuclideanSpace ℝ (Fin d)) (idx : ℕ → Fin n)
    (u : ℕ → Fin K → EuclideanSpace ℝ (Fin d)) : zossIterate f K μ_sm α S w₀ idx u 0 = w₀ := rfl

/-- Inductive step `t + 1` of `zossIterate`. -/
@[simp]
theorem zossIterate_succ {d n : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (K : ℕ)
    (μ_sm : ℝ) (α : ℕ → ℝ) (S : Fin n → Z) (w₀ : EuclideanSpace ℝ (Fin d)) (idx : ℕ → Fin n)
    (u : ℕ → Fin K → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    zossIterate f K μ_sm α S w₀ idx u (t + 1) =
      zossStep f K μ_sm (α (t + 1)) (S (idx (t + 1))) (u (t + 1))
        (zossIterate f K μ_sm α S w₀ idx u t) := rfl

/-- Defining recursion identity for `zossIterate`. -/
theorem zossIterate_def {d n : ℕ} {Z : Type*} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (K : ℕ)
    (μ_sm : ℝ) (α : ℕ → ℝ) (S : Fin n → Z) (w₀ : EuclideanSpace ℝ (Fin d)) (idx : ℕ → Fin n)
    (u : ℕ → Fin K → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    zossIterate f K μ_sm α S w₀ idx u t =
      Nat.rec w₀ (fun s w ↦ zossStep f K μ_sm (α (s + 1)) (S (idx (s + 1))) (u (s + 1)) w) t := by
  induction t with | zero => rfl | succ s ih => rw [zossIterate_succ, ih]

private lemma continuous_uncurry_fin_loss {d n : ℕ} {Z : Type*}
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (S : Fin n → Z)
    (hf : ∀ z : Z, Continuous fun w ↦ f w z) :
    Continuous
      (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (i : Fin n) ↦ f w (S i)) := by
  rw [continuous_iff_continuousAt]; rintro ⟨w, i⟩
  refine ((hf (S i)).continuousAt.comp continuousAt_fst).congr ?_
  filter_upwards [continuousAt_snd ((isOpen_discrete {i}).mem_nhds (Set.mem_singleton i))]
    with p hp
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp; simp [Function.uncurry, hp]

private lemma continuous_zossStep_prod {d n K : ℕ} {Z : Type*}
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (hf : ∀ z : Z, Continuous fun w ↦ f w z)
    (μ_sm α : ℝ) (S : Fin n → Z) :
    Continuous
      (fun q : EuclideanSpace ℝ (Fin d) × Fin n × (Fin K → EuclideanSpace ℝ (Fin d)) ↦
        zossStep f K μ_sm α (S q.2.1) q.2.2 q.1) := by
  let fS : EuclideanSpace ℝ (Fin d) × Fin n → ℝ := fun p ↦ f p.1 (S p.2)
  have hfS : Continuous fS := continuous_uncurry_fin_loss f S hf
  have hrew :
      (fun q : EuclideanSpace ℝ (Fin d) × Fin n × (Fin K → EuclideanSpace ℝ (Fin d)) ↦
        zossStep f K μ_sm α (S q.2.1) q.2.2 q.1) =
      fun q ↦ q.1 - α • ((1 / (K : ℝ)) • ∑ k : Fin K,
        ((fS (q.1 + μ_sm • q.2.2 k, q.2.1) - fS (q.1, q.2.1)) / μ_sm) • q.2.2 k) := rfl
  rw [hrew]; fun_prop

private lemma measurable_zossIterate_of_continuous_le {d n K : ℕ} {Ω Z : Type*}
    {m : MeasurableSpace Ω} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf : ∀ z : Z, Continuous fun w ↦ f w z) (μ_sm : ℝ) (α : ℕ → ℝ) (S : Fin n → Z)
    (w₀ : EuclideanSpace ℝ (Fin d)) {idx : ℕ → Ω → Fin n}
    {u : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)} (t : ℕ)
    (hidx : ∀ s ∈ Finset.Icc 1 t, Measurable[m] (idx s))
    (hu : ∀ s ∈ Finset.Icc 1 t, ∀ k : Fin K, Measurable[m] (u s k)) :
    Measurable[m]
      (fun ω ↦ zossIterate f K μ_sm α S w₀ (fun s ↦ idx s ω) (fun s k ↦ u s k ω) t) := by
  let fS : EuclideanSpace ℝ (Fin d) → Fin n → ℝ := fun w i ↦ f w (S i)
  have hfS_meas : Measurable (Function.uncurry fS) :=
    (continuous_uncurry_fin_loss f S hf).measurable
  induction t with
  | zero => simpa only [zossIterate_zero] using measurable_const
  | succ s ih =>
    have hsub := Finset.Icc_subset_Icc_right (a := 1) (Nat.le_succ s)
    have ih' := ih (fun r hr ↦ hidx r (hsub hr)) (fun r hr k ↦ hu r (hsub hr) k)
    have hs_mem : s + 1 ∈ Finset.Icc 1 (s + 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
    exact @measurable_zossStep_comp d K Ω (Fin n) m inferInstance fS hfS_meas μ_sm (α (s + 1))
      (idx (s + 1)) (hidx (s + 1) hs_mem) (fun ω k ↦ u (s + 1) k ω)
      (measurable_pi_iff.2 (hu (s + 1) hs_mem)) _ ih'

end ZoSSUpdates

/-! ### Section 3: Taylor Remainder Bound and Conditional Variance Reduction (Lemma 1) -/

section TaylorAndVarianceReduction

/-- Pointwise quadratic-remainder bound comparing the `K`-point ZoSS directional difference
`zossDir f K μ_sm w z u` to the rank-1 Gaussian directional estimator
`ProbabilityTheory.gaussianDirectionalEstimator (g w z) u` when `f (·, z)` has `β`-Lipschitz
gradient `g (·, z)` and `0 < μ_sm`. -/
theorem norm_zossDir_sub_directionalEstimator_le {d K : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β μ_sm : ℝ} {z : Z}
    (hsmooth : TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z)) (hμ : 0 < μ_sm)
    (w : EuclideanSpace ℝ (Fin d)) (u : Fin K → EuclideanSpace ℝ (Fin d)) :
    ‖zossDir f K μ_sm w z u - ProbabilityTheory.gaussianDirectionalEstimator (g w z) u‖ ≤
      ((μ_sm * β) / (2 * (K : ℝ))) * ∑ k : Fin K, ‖u k‖ ^ 3 := by
  have hdiff : zossDir f K μ_sm w z u - ProbabilityTheory.gaussianDirectionalEstimator (g w z) u =
      (1 / (K : ℝ)) • ∑ k : Fin K,
        ((f (w + μ_sm • u k) z - f w z) / μ_sm - ⟪g w z, u k⟫_ℝ) • u k := by
    rw [zossDir_apply, ProbabilityTheory.gaussianDirectionalEstimator_def, ← smul_sub,
      ← Finset.sum_sub_distrib]
    exact congrArg ((1 / (K : ℝ)) • ·) (Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm)
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum_le :
      ‖∑ k : Fin K, ((f (w + μ_sm • u k) z - f w z) / μ_sm - ⟪g w z, u k⟫_ℝ) • u k‖ ≤
        ∑ k : Fin K, (μ_sm * β / 2) * ‖u k‖ ^ 3 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hquot :
        |(f (w + μ_sm • u k) z - f w z) / μ_sm - ⟪g w z, u k⟫_ℝ| ≤ (μ_sm * β / 2) * ‖u k‖ ^ 2 := by
      have heq : (f (w + μ_sm • u k) z - f w z) / μ_sm - ⟪g w z, u k⟫_ℝ =
          (f (w + μ_sm • u k) z - f w z - ⟪g w z, μ_sm • u k⟫_ℝ) / μ_sm := by
        rw [real_inner_smul_right]; have hμ0 := hμ.ne'; field_simp
      rw [heq, abs_div, abs_of_pos hμ]
      have hsand := hsmooth.abs_sub_sub_inner_le w (w + μ_sm • u k)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow] at hsand
      exact (div_le_div_of_nonneg_right hsand hμ.le).trans_eq (by have hμ0 := hμ.ne'; field_simp)
    calc |(f (w + μ_sm • u k) z - f w z) / μ_sm - ⟪g w z, u k⟫_ℝ| * ‖u k‖ ≤
          ((μ_sm * β / 2) * ‖u k‖ ^ 2) * ‖u k‖ := mul_le_mul_of_nonneg_right hquot (norm_nonneg _)
      _ = (μ_sm * β / 2) * ‖u k‖ ^ 3 := by ring
  calc (1 / (K : ℝ)) *
        ‖∑ k : Fin K, ((f (w + μ_sm • u k) z - f w z) / μ_sm - ⟪g w z, u k⟫_ℝ) • u k‖ ≤
        (1 / (K : ℝ)) * ∑ k : Fin K, (μ_sm * β / 2) * ‖u k‖ ^ 3 :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((μ_sm * β) / (2 * (K : ℝ))) * ∑ k : Fin K, ‖u k‖ ^ 3 := by
      rw [← Finset.mul_sum]
      by_cases hK0 : (K : ℝ) = 0
      · simp [hK0]
      · field_simp

/-- Conditional $L^1$ variance-reduction inequality for the `K`-sample rank-1 Gaussian directional
estimator given `mV` when `1 ≤ d`, `1 ≤ K`, `V` is `mV`-measurable and integrable, and `U` is an
i.i.d. `stdGaussian` family independent of `mV`. -/
theorem lemma1_variance_reduction_zero_mean
    {Ω : Type*} {mV mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hmV : mV ≤ mΩ)
    {V : Ω → EuclideanSpace ℝ (Fin d)} (hV_meas : Measurable[mV] V) (hV_int : Integrable V P)
    {U : Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hVU_indep : Indep mV (MeasurableSpace.comap (fun ω k ↦ U k ω) inferInstance) P)
    (hU_indep : iIndepFun U P)
    (hU_law : ∀ k : Fin K, HasLaw (U k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    P[fun ω ↦ ‖ProbabilityTheory.gaussianDirectionalEstimator (V ω) (fun k ↦ U k ω) - V ω‖ |
        mV] ≤ᵐ[P]
      fun ω ↦ Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) * ‖V ω‖ := by
  simpa only [Fintype.card_fin] using
    ProbabilityTheory.condExp_norm_gaussianDirectionalEstimator_sub_le_ae
      (ι := Fin d) (by simpa only [Fintype.card_fin] using hd) hK hmV hV_meas hV_int
      hVU_indep hU_indep hU_law

end TaylorAndVarianceReduction

/-! ### Section 4: Iterate Integrability and ZoSS Growth Recursion (Lemma 2) -/

section GrowthRecursion

private lemma norm_zossDir_le_of_lipschitz {d K : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L μ_sm : ℝ}
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (w : EuclideanSpace ℝ (Fin d)) (z : Z)
    (u : Fin K → EuclideanSpace ℝ (Fin d)) :
    ‖zossDir f K μ_sm w z u‖ ≤ (L / (K : ℝ)) * ∑ k : Fin K, ‖u k‖ ^ 2 := by
  rw [zossDir_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum :
      ‖∑ k : Fin K, ((f (w + μ_sm • u k) z - f w z) / μ_sm) • u k‖ ≤
        ∑ k : Fin K, L * ‖u k‖ ^ 2 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hμ]
    have hlip := hL z (w + μ_sm • u k) w
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hμ.le] at hlip
    have hdiv : |f (w + μ_sm • u k) z - f w z| / μ_sm ≤ L * ‖u k‖ :=
      (div_le_div_of_nonneg_right hlip hμ.le).trans_eq (by have hμ0 := hμ.ne'; field_simp)
    calc
      (|f (w + μ_sm • u k) z - f w z| / μ_sm) * ‖u k‖
          ≤ (L * ‖u k‖) * ‖u k‖ := mul_le_mul_of_nonneg_right hdiv (norm_nonneg (u k))
      _ = L * ‖u k‖ ^ 2 := by ring
  calc
    (1 / (K : ℝ)) * ‖∑ k : Fin K, ((f (w + μ_sm • u k) z - f w z) / μ_sm) • u k‖
        ≤ (1 / (K : ℝ)) * ∑ k : Fin K, L * ‖u k‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (L / (K : ℝ)) * ∑ k : Fin K, ‖u k‖ ^ 2 := by rw [← Finset.mul_sum]; ring

private lemma norm_zossStep_sub_le_of_lipschitz {d K : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L μ_sm : ℝ}
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (α : ℝ) (z z' : Z) (w w' : EuclideanSpace ℝ (Fin d))
    (u : Fin K → EuclideanSpace ℝ (Fin d)) :
    ‖zossStep f K μ_sm α z u w - zossStep f K μ_sm α z' u w'‖ ≤
      ‖w - w'‖ + (2 * |α| * (L / (K : ℝ))) * ∑ k : Fin K, ‖u k‖ ^ 2 := by
  rw [zossStep_apply, zossStep_apply]
  set d₁ := zossDir f K μ_sm w z u
  set d₂ := zossDir f K μ_sm w' z' u
  have hsplit : (w - α • d₁) - (w' - α • d₂) = (w - w') - α • (d₁ - d₂) := by
    rw [smul_sub]; abel
  rw [hsplit]
  have hd_norm : ‖d₁ - d₂‖ ≤ 2 * ((L / (K : ℝ)) * ∑ k : Fin K, ‖u k‖ ^ 2) := by
    linarith [norm_sub_le d₁ d₂, norm_zossDir_le_of_lipschitz hL hμ w z u,
      norm_zossDir_le_of_lipschitz hL hμ w' z' u]
  calc
    ‖(w - w') - α • (d₁ - d₂)‖ ≤ ‖w - w'‖ + ‖α • (d₁ - d₂)‖ := norm_sub_le _ _
    _ = ‖w - w'‖ + |α| * ‖d₁ - d₂‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖w - w'‖ + |α| * (2 * ((L / (K : ℝ)) * ∑ k : Fin K, ‖u k‖ ^ 2)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hd_norm (abs_nonneg _)) _
    _ = ‖w - w'‖ + (2 * |α| * (L / (K : ℝ))) * ∑ k : Fin K, ‖u k‖ ^ 2 := by ring

/-- Integrability of `ω ↦ ‖W t ω - W' t ω‖` for step `t` when `0 < μ_sm`, `f (·, z)` is `β`-smooth
and `L`-Lipschitz, and each `U s k` (`1 ≤ s ≤ t`) has law `stdGaussian`. -/
theorem integrable_zossIterate_norm_sub {Ω Z : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n K : ℕ} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm : ℝ}
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (α : ℕ → ℝ) (S S' : Fin n → Z) (w₀ w₀' : EuclideanSpace ℝ (Fin d))
    (idx : ℕ → Ω → Fin n) (u : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d))
    (hidx_meas : ∀ s : ℕ, Measurable (idx s))
    (hu_meas : ∀ s : ℕ, ∀ k : Fin K, Measurable (u s k)) (t : ℕ)
    (hu_law : ∀ s ∈ Finset.Icc 1 t, ∀ k : Fin K,
      HasLaw (u s k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    Integrable (fun ω ↦
      ‖zossIterate f K μ_sm α S w₀ (fun s ↦ idx s ω) (fun s k ↦ u s k ω) t -
        zossIterate f K μ_sm α S' w₀' (fun s ↦ idx s ω) (fun s k ↦ u s k ω) t‖) P := by
  have hf_cont : ∀ z : Z, Continuous fun w ↦ f w z := fun z ↦ (hsmooth z).continuous
  induction t with
  | zero => simpa only [zossIterate_zero] using integrable_const ‖w₀ - w₀'‖
  | succ s ih =>
    have ih' := ih fun r hr k ↦
      hu_law r (Finset.Icc_subset_Icc_right (a := 1) (Nat.le_succ s) hr) k
    have hW_meas := measurable_zossIterate_of_continuous_le hf_cont μ_sm α S w₀ (s + 1)
      (fun r _ ↦ hidx_meas r) (fun r _ k ↦ hu_meas r k)
    have hW'_meas := measurable_zossIterate_of_continuous_le hf_cont μ_sm α S' w₀' (s + 1)
      (fun r _ ↦ hidx_meas r) (fun r _ k ↦ hu_meas r k)
    have haesm : AEStronglyMeasurable (fun ω ↦
        ‖zossIterate f K μ_sm α S w₀ (fun r ↦ idx r ω) (fun r k ↦ u r k ω) (s + 1) -
          zossIterate f K μ_sm α S' w₀' (fun r ↦ idx r ω) (fun r k ↦ u r k ω) (s + 1)‖) P :=
      (hW_meas.sub hW'_meas).norm.aestronglyMeasurable
    have hs_mem : s + 1 ∈ Finset.Icc 1 (s + 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
    have hu_sq_int : ∀ k : Fin K, Integrable (fun ω ↦ ‖u (s + 1) k ω‖ ^ 2) P := fun k ↦
      (hu_law (s + 1) hs_mem k).integrable_fun_comp
        (ProbabilityTheory.integrable_norm_pow_stdGaussian 2)
    have hdom_int : Integrable (fun ω ↦
        ‖zossIterate f K μ_sm α S w₀ (fun r ↦ idx r ω) (fun r k ↦ u r k ω) s -
          zossIterate f K μ_sm α S' w₀' (fun r ↦ idx r ω) (fun r k ↦ u r k ω) s‖ +
        (2 * |α (s + 1)| * (L / (K : ℝ))) * ∑ k : Fin K, ‖u (s + 1) k ω‖ ^ 2) P :=
      ih'.add ((integrable_finsetSum Finset.univ fun k _ ↦ hu_sq_int k).const_mul _)
    refine hdom_int.mono' haesm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), zossIterate_succ, zossIterate_succ]
    exact norm_zossStep_sub_le_of_lipschitz hL hμ (α (s + 1)) (S (idx (s + 1) ω))
      (S' (idx (s + 1) ω)) _ _ (fun k ↦ u (s + 1) k ω)

private lemma integral_norm_zossStep_sub_le {Ω Z : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β μ_sm α : ℝ} {z z' : Z}
    (hsmooth_z : TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hsmooth_z' : TauCeti.HasLipschitzGrad β (fun w ↦ f w z') (fun w ↦ g w z'))
    (hμ : 0 < μ_sm) (hα : 0 ≤ α) {U : Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hU_indep : iIndepFun U P)
    (hU_law : ∀ k : Fin K, HasLaw (U k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (w w' : EuclideanSpace ℝ (Fin d)) {A B : ℝ}
    (hgrad : ‖(w - α • g w z) - (w' - α • g w' z')‖ ≤ A) (hdiff : ‖g w z - g w' z'‖ ≤ B) :
    ∫ ω, ‖zossStep f K μ_sm α z (fun k ↦ U k ω) w -
        zossStep f K μ_sm α z' (fun k ↦ U k ω) w'‖ ∂P ≤
      A + α * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) * B +
        μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) := by
  set v : EuclideanSpace ℝ (Fin d) := g w z - g w' z'
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hβ_nn : 0 ≤ β := hsmooth_z.nonneg
  have hpt : ∀ u : Fin K → EuclideanSpace ℝ (Fin d),
      ‖zossStep f K μ_sm α z u w - zossStep f K μ_sm α z' u w'‖ ≤
        A + ((μ_sm * β * α) / (K : ℝ)) * ∑ k : Fin K, ‖u k‖ ^ 3 +
          α * ‖ProbabilityTheory.gaussianDirectionalEstimator v u - v‖ := by
    intro u
    set e₁ := zossDir f K μ_sm w z u - ProbabilityTheory.gaussianDirectionalEstimator (g w z) u
    set e₂ := zossDir f K μ_sm w' z' u - ProbabilityTheory.gaussianDirectionalEstimator (g w' z') u
    set e₃ := ProbabilityTheory.gaussianDirectionalEstimator v u - v
    have hg_lin : ProbabilityTheory.gaussianDirectionalEstimator (g w z) u -
        ProbabilityTheory.gaussianDirectionalEstimator (g w' z') u =
        ProbabilityTheory.gaussianDirectionalEstimator v u := by
      simp only [ProbabilityTheory.gaussianDirectionalEstimator_def, ← smul_sub,
        ← Finset.sum_sub_distrib, v]
      exact congrArg ((1 / (K : ℝ)) • ·)
        (Finset.sum_congr rfl fun k _ ↦ by rw [← sub_smul, ← inner_sub_left])
    have hdecomp : zossStep f K μ_sm α z u w - zossStep f K μ_sm α z' u w' =
        ((w - α • g w z) - (w' - α • g w' z')) - α • e₁ + α • e₂ - α • e₃ := by
      have hg1 : zossDir f K μ_sm w z u =
          e₁ + ProbabilityTheory.gaussianDirectionalEstimator (g w z) u := by dsimp [e₁]; abel
      have hg2 : zossDir f K μ_sm w' z' u =
          e₂ + ProbabilityTheory.gaussianDirectionalEstimator (g w' z') u := by dsimp [e₂]; abel
      have hg3 : ProbabilityTheory.gaussianDirectionalEstimator v u = e₃ + v := by dsimp [e₃]; abel
      rw [zossStep_apply, zossStep_apply, hg1, hg2]
      calc
        (w - α • (e₁ + ProbabilityTheory.gaussianDirectionalEstimator (g w z) u)) -
            (w' - α • (e₂ + ProbabilityTheory.gaussianDirectionalEstimator (g w' z') u))
            = (w - w') - α • (ProbabilityTheory.gaussianDirectionalEstimator (g w z) u -
                ProbabilityTheory.gaussianDirectionalEstimator (g w' z') u) -
                α • e₁ + α • e₂ := by simp only [smul_add, smul_sub]; abel
        _ = (w - w') - α • (e₃ + v) - α • e₁ + α • e₂ := by rw [hg_lin, hg3]
        _ = ((w - α • g w z) - (w' - α • g w' z')) - α • e₁ + α • e₂ - α • e₃ := by
              dsimp only [v]; simp only [smul_add, smul_sub]; abel
    have hnorm_decomp : ‖zossStep f K μ_sm α z u w - zossStep f K μ_sm α z' u w'‖ ≤
        ‖(w - α • g w z) - (w' - α • g w' z')‖ + α * ‖e₁‖ + α * ‖e₂‖ + α * ‖e₃‖ := by
      rw [hdecomp]
      have h1 := norm_sub_le (((w - α • g w z) - (w' - α • g w' z')) - α • e₁ + α • e₂) (α • e₃)
      have h2 := norm_add_le (((w - α • g w z) - (w' - α • g w' z')) - α • e₁) (α • e₂)
      have h3 := norm_sub_le ((w - α • g w z) - (w' - α • g w' z')) (α • e₁)
      rw [norm_smul, Real.norm_of_nonneg hα] at h1 h2 h3; linarith
    have he₁ := norm_zossDir_sub_directionalEstimator_le hsmooth_z hμ w u
    have he₂ := norm_zossDir_sub_directionalEstimator_le hsmooth_z' hμ w' u
    have he_sum : α * ‖e₁‖ + α * ‖e₂‖ ≤ ((μ_sm * β * α) / (K : ℝ)) * ∑ k : Fin K, ‖u k‖ ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left he₁ hα; have h2 := mul_le_mul_of_nonneg_left he₂ hα
      have halg : α * (((μ_sm * β) / (2 * (K : ℝ))) * ∑ k : Fin K, ‖u k‖ ^ 3) +
          α * (((μ_sm * β) / (2 * (K : ℝ))) * ∑ k : Fin K, ‖u k‖ ^ 3) =
          ((μ_sm * β * α) / (K : ℝ)) * ∑ k : Fin K, ‖u k‖ ^ 3 := by field_simp; ring
      linarith
    linarith
  have hcub_int : ∀ k : Fin K, Integrable (fun ω ↦ ‖U k ω‖ ^ 3) P := fun k ↦
    ProbabilityTheory.integrable_norm_cubed_of_hasLaw_stdGaussian (hU_law k)
  have hest_int := ProbabilityTheory.integrable_gaussianDirectionalEstimator
    (integrable_const v) (indepFun_const_left v (fun ω k ↦ U k ω)) hU_law
  let err : Ω → ℝ := fun ω ↦ ‖ProbabilityTheory.gaussianDirectionalEstimator v (fun k ↦ U k ω) - v‖
  have herr_int : Integrable err P := (hest_int.sub (integrable_const v)).norm
  let cub : Ω → ℝ := fun ω ↦ ((μ_sm * β * α) / (K : ℝ)) * ∑ k : Fin K, ‖U k ω‖ ^ 3
  have hcub_sum_int : Integrable cub P :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hcub_int k).const_mul _
  have hint_le :
      ∫ ω, ‖zossStep f K μ_sm α z (fun k ↦ U k ω) w -
          zossStep f K μ_sm α z' (fun k ↦ U k ω) w'‖ ∂P ≤
        ∫ ω, (A + cub ω + α * err ω) ∂P :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (((integrable_const A).add hcub_sum_int).add (herr_int.const_mul α))
      (Eventually.of_forall fun ω ↦ hpt (fun k ↦ U k ω))
  have hint_split : ∫ ω, (A + cub ω + α * err ω) ∂P = A + ∫ ω, cub ω ∂P + α * ∫ ω, err ω ∂P := by
    have h1 : ∫ ω, (A + cub ω + α * err ω) ∂P = ∫ ω, (A + cub ω) ∂P + ∫ ω, α * err ω ∂P :=
      integral_add ((integrable_const A).add hcub_sum_int) (herr_int.const_mul α)
    have h2 : ∫ ω, (A + cub ω) ∂P = ∫ _ω, A ∂P + ∫ ω, cub ω ∂P :=
      integral_add (integrable_const A) hcub_sum_int
    rw [h1, h2, integral_const, probReal_univ, one_smul, integral_const_mul α err]
  have hcub_le : ∫ ω, cub ω ∂P ≤ μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) := by
    have hcub_eq : ∫ ω, cub ω ∂P =
        ((μ_sm * β * α) / (K : ℝ)) * ∑ k : Fin K, ∫ ω, ‖U k ω‖ ^ 3 ∂P := by
      dsimp only [cub]; rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hcub_int k]
    rw [hcub_eq]
    have hsum_cub :
        ∑ k : Fin K, ∫ ω, ‖U k ω‖ ^ 3 ∂P ≤ ∑ _k : Fin K, (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) :=
      Finset.sum_le_sum fun k _ ↦ by
        simpa only [Fintype.card_fin] using
          ProbabilityTheory.integral_norm_cubed_le_of_hasLaw_stdGaussian (hU_law k)
    refine (mul_le_mul_of_nonneg_left hsum_cub (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have herr_le : α * ∫ ω, err ω ∂P ≤ α * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) * B := by
    have h1 := ProbabilityTheory.integral_norm_gaussianDirectionalEstimator_sub_le_three_sub_one
      (ι := Fin d) (by simpa only [Fintype.card_fin] using hd) hK v U hU_indep hU_law
    rw [Fintype.card_fin] at h1
    have h2 : Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) * ‖v‖ ≤
        Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) * B :=
      mul_le_mul_of_nonneg_left hdiff (Real.sqrt_nonneg _)
    calc α * ∫ ω, err ω ∂P ≤ α * (Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) * B) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hα
      _ = α * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) * B := by ring
  linarith

/-- **ZoSS Growth Recursion (same data point, nonconvex `β`-smooth case):**
for `w, w' : EuclideanSpace ℝ (Fin d)`, `z : Z`, `0 < μ_sm`, `0 ≤ α`, and i.i.d. `stdGaussian`
directions `U`, `E[‖zossStep f K μ_sm α z U w - zossStep f K μ_sm α z U w'‖]` is at most
`(1 + β * α + α * √((3d - 1)/K) * β) * ‖w - w'‖ + μ_sm * β * α * (3 + d)^(3/2)`. -/
theorem lemma2_zoss_growth_recursion_same {Ω Z : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β μ_sm α : ℝ} {z : Z}
    (hsmooth : TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hμ : 0 < μ_sm) (hα : 0 ≤ α) {U : Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hU_indep : iIndepFun U P)
    (hU_law : ∀ k : Fin K, HasLaw (U k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (w w' : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖zossStep f K μ_sm α z (fun k ↦ U k ω) w -
        zossStep f K μ_sm α z (fun k ↦ U k ω) w'‖ ∂P ≤
      (1 + β * α + α * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) * β) * ‖w - w'‖ +
        μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) := by
  have hgrad : ‖(w - α • g w z) - (w' - α • g w' z)‖ ≤ (1 + β * α) * ‖w - w'‖ := by
    have h0 := Optimization.norm_gradStep_sub_le_of_hasLipschitzGrad hsmooth hα w w'
    simp only [Optimization.gradStep_apply] at h0
    linarith [show (1 + α * β) * ‖w - w'‖ = (1 + β * α) * ‖w - w'‖ by ring]
  exact (integral_norm_zossStep_sub_le hd hK hsmooth hsmooth hμ hα hU_indep hU_law
    w w' hgrad (hsmooth.lipschitz w w')).trans_eq (by ring)

/-- **ZoSS Growth Recursion (same data point, convex `β`-smooth case with `α * β ≤ 2`):**
for `w, w' : EuclideanSpace ℝ (Fin d)`, `z : Z`, `0 < μ_sm`, `0 ≤ α`, `α * β ≤ 2`, and i.i.d.
`stdGaussian` directions `U`, `E[‖zossStep f K μ_sm α z U w - zossStep f K μ_sm α z U w'‖]` is
at most `(1 + α * √((3d - 1)/K) * β) * ‖w - w'‖ + μ_sm * β * α * (3 + d)^(3/2)`. -/
theorem lemma2_zoss_growth_recursion_same_convex {Ω Z : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β μ_sm α : ℝ} {z : Z}
    (hconv : ConvexOn ℝ Set.univ (fun w ↦ f w z))
    (hsmooth : TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hμ : 0 < μ_sm) (hα : 0 ≤ α) (hαβ : α * β ≤ 2)
    {U : Fin K → Ω → EuclideanSpace ℝ (Fin d)} (hU_indep : iIndepFun U P)
    (hU_law : ∀ k : Fin K, HasLaw (U k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (w w' : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖zossStep f K μ_sm α z (fun k ↦ U k ω) w -
        zossStep f K μ_sm α z (fun k ↦ U k ω) w'‖ ∂P ≤
      (1 + α * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) * β) * ‖w - w'‖ +
        μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) := by
  have hgrad : ‖(w - α • g w z) - (w' - α • g w' z)‖ ≤ ‖w - w'‖ := by
    have h0 := Optimization.norm_gradStep_sub_le_of_convexOn_of_hasLipschitzGrad
      hconv hsmooth hα hαβ w w'
    simpa only [Optimization.gradStep_apply] using h0
  exact (integral_norm_zossStep_sub_le hd hK hsmooth hsmooth hμ hα hU_indep hU_law
    w w' hgrad (hsmooth.lipschitz w w')).trans_eq (by ring)

/-- **ZoSS Growth Recursion (differing data points `z, z'`):**
for `w, w' : EuclideanSpace ℝ (Fin d)`, `z, z' : Z`, `0 < μ_sm`, `0 ≤ α`, `L`-Lipschitz and
`β`-smooth losses, and i.i.d. `stdGaussian` directions `U`,
`E[‖zossStep f K μ_sm α z U w - zossStep f K μ_sm α z' U w'‖]` is at most
`‖w - w'‖ + 2 * α * L * gammaKd d K + μ_sm * β * α * (3 + d)^(3/2)`. -/
theorem lemma2_zoss_growth_recursion_diff {Ω Z : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm α : ℝ} {z z' : Z}
    (hsmooth_z : TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hsmooth_z' : TauCeti.HasLipschitzGrad β (fun w ↦ f w z') (fun w ↦ g w z')) (hL_nn : 0 ≤ L)
    (hL_z : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hL_z' : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z' - f w₂ z'| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (hα : 0 ≤ α) {U : Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hU_indep : iIndepFun U P)
    (hU_law : ∀ k : Fin K, HasLaw (U k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (w w' : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖zossStep f K μ_sm α z (fun k ↦ U k ω) w -
        zossStep f K μ_sm α z' (fun k ↦ U k ω) w'‖ ∂P ≤
      ‖w - w'‖ + 2 * α * L * gammaKd d K +
        μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) := by
  have hg1 : ‖g w z‖ ≤ L := norm_grad_le_of_lipschitz hL_nn hL_z (hsmooth_z.hasFDerivAt w)
  have hg2 : ‖g w' z'‖ ≤ L := norm_grad_le_of_lipschitz hL_nn hL_z' (hsmooth_z'.hasFDerivAt w')
  have hdiff : ‖g w z - g w' z'‖ ≤ 2 * L := by linarith [norm_sub_le (g w z) (g w' z')]
  have hgrad : ‖(w - α • g w z) - (w' - α • g w' z')‖ ≤ ‖w - w'‖ + 2 * α * L := by
    have hsplit : (w - α • g w z) - (w' - α • g w' z') =
        (w - w') - α • (g w z - g w' z') := by rw [smul_sub]; abel
    rw [hsplit]
    calc ‖(w - w') - α • (g w z - g w' z')‖ ≤ ‖w - w'‖ + ‖α • (g w z - g w' z')‖ :=
          norm_sub_le _ _
      _ = ‖w - w'‖ + α * ‖g w z - g w' z'‖ := by rw [norm_smul, Real.norm_of_nonneg hα]
      _ ≤ ‖w - w'‖ + α * (2 * L) := add_le_add_right (mul_le_mul_of_nonneg_left hdiff hα) _
      _ = ‖w - w'‖ + 2 * α * L := by ring
  refine (integral_norm_zossStep_sub_le hd hK hsmooth_z hsmooth_z' hμ hα hU_indep hU_law
    w w' hgrad hdiff).trans_eq ?_
  rw [gammaKd_apply]; ring

end GrowthRecursion

/-! ### Section 5: Stopping Time, Good Event, and Conditional Recurrence Bridge -/

section StoppingTimeAndRecurrence

/-- First iteration index `t ∈ Finset.Icc 1 T` at which the sampled index sequence `I` hits
`iStar`, or `T + 1` if `iStar` is not sampled during steps `1, ..., T`. -/
def firstHitTime (T : ℕ) {n : ℕ} (iStar : Fin n) (I : ℕ → Fin n) : ℕ :=
  if h : ((Finset.Icc 1 T).filter fun t ↦ I t = iStar).Nonempty then
    ((Finset.Icc 1 T).filter fun t ↦ I t = iStar).min' h
  else T + 1

/-- Defining formula for `firstHitTime`. -/
theorem firstHitTime_def (T : ℕ) {n : ℕ} (iStar : Fin n) (I : ℕ → Fin n) :
    firstHitTime T iStar I = if h : ((Finset.Icc 1 T).filter fun t ↦ I t = iStar).Nonempty then
      ((Finset.Icc 1 T).filter fun t ↦ I t = iStar).min' h else T + 1 := rfl

/-- The first hit time is always at least `1`. -/
theorem one_le_firstHitTime (T : ℕ) {n : ℕ} (iStar : Fin n) (I : ℕ → Fin n) :
    1 ≤ firstHitTime T iStar I := by
  rw [firstHitTime_def]; split_ifs with h
  · exact (Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.min'_mem _ h)).1).1
  · omega

/-- The first hit time is always at most `T + 1`. -/
theorem firstHitTime_le_succ (T : ℕ) {n : ℕ} (iStar : Fin n) (I : ℕ → Fin n) :
    firstHitTime T iStar I ≤ T + 1 := by
  rw [firstHitTime_def]; split_ifs with h
  · have hm := (Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.min'_mem _ h)).1).2; omega
  · exact le_rfl

/-- Strict lower bound characterization for `firstHitTime`: for `t₀ ≤ T`,
`t₀ < firstHitTime T iStar I` if and only if `I t ≠ iStar` for all `t ∈ Finset.Icc 1 t₀`. -/
theorem gt_firstHitTime_iff {T t₀ : ℕ} (ht₀ : t₀ ≤ T) {n : ℕ} (iStar : Fin n) (I : ℕ → Fin n) :
    t₀ < firstHitTime T iStar I ↔ ∀ t ∈ Finset.Icc 1 t₀, I t ≠ iStar := by
  rw [firstHitTime_def]; split_ifs with h
  · constructor
    · intro hlt t ht hit
      have ht_icc := Finset.mem_Icc.1 ht
      have ht_mem : t ∈ (Finset.Icc 1 T).filter fun s ↦ I s = iStar :=
        Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨ht_icc.1, ht_icc.2.trans ht₀⟩, hit⟩
      have hmin_le := Finset.min'_le _ t ht_mem; have ht_le := ht_icc.2; omega
    · intro hne; by_contra! hle
      have hmin_mem := Finset.mem_filter.1 (Finset.min'_mem _ h)
      exact hne _ (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hmin_mem.1).1, hle⟩) hmin_mem.2
  · constructor
    · intro _ t ht hit
      have ht_icc := Finset.mem_Icc.1 ht
      have ht_mem : t ∈ (Finset.Icc 1 T).filter fun s ↦ I s = iStar :=
        Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨ht_icc.1, ht_icc.2.trans ht₀⟩, hit⟩
      exact h ⟨t, ht_mem⟩
    · intro _; omega

/-- Non-strict lower bound characterization for `firstHitTime`: for `t₀ ≤ T + 1`,
`t₀ ≤ firstHitTime T iStar I` if and only if `I t ≠ iStar` for all `t ∈ Finset.Ico 1 t₀`. -/
theorem le_firstHitTime_iff {T t₀ : ℕ} (ht₀ : t₀ ≤ T + 1) {n : ℕ} (iStar : Fin n)
    (I : ℕ → Fin n) :
    t₀ ≤ firstHitTime T iStar I ↔ ∀ t ∈ Finset.Ico 1 t₀, I t ≠ iStar := by
  cases t₀ with
  | zero => simp
  | succ k =>
    have hk : k ≤ T := by omega
    have hrew : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hrew, Nat.succ_le_iff, gt_firstHitTime_iff hk]

/-- Good event `ℰ_{δ_{t₀}} = {ω | t₀ < firstHitTime T iStar (fun t ↦ I t ω)}` that the differing
sample coordinate `iStar` is not selected during the first `t₀` iterations. -/
def eventDeltaZero {Ω : Type*} (T t₀ : ℕ) {n : ℕ} (iStar : Fin n) (I : ℕ → Ω → Fin n) : Set Ω :=
  {ω | t₀ < firstHitTime T iStar (fun t ↦ I t ω)}

/-- Defining equation for `eventDeltaZero`. -/
theorem eventDeltaZero_def {Ω : Type*} (T t₀ : ℕ) {n : ℕ} (iStar : Fin n) (I : ℕ → Ω → Fin n) :
    eventDeltaZero T t₀ iStar I = {ω | t₀ < firstHitTime T iStar (fun t ↦ I t ω)} := rfl

/-- Membership characterization for `eventDeltaZero`. -/
@[simp, grind =]
theorem mem_eventDeltaZero_iff {Ω : Type*} (T t₀ : ℕ) {n : ℕ} (iStar : Fin n)
    (I : ℕ → Ω → Fin n) (ω : Ω) :
    ω ∈ eventDeltaZero T t₀ iStar I ↔ t₀ < firstHitTime T iStar (fun t ↦ I t ω) := Iff.rfl

/-- For `t₀ ≤ T`, `ω ∈ eventDeltaZero T t₀ iStar I` if and only if `I t ω ≠ iStar` for every
`t ∈ Finset.Icc 1 t₀`. -/
theorem mem_eventDeltaZero_iff_forall {Ω : Type*} {T t₀ : ℕ} (ht₀ : t₀ ≤ T) {n : ℕ}
    (iStar : Fin n) (I : ℕ → Ω → Fin n) (ω : Ω) :
    ω ∈ eventDeltaZero T t₀ iStar I ↔ ∀ t ∈ Finset.Icc 1 t₀, I t ω ≠ iStar := by
  rw [mem_eventDeltaZero_iff, gt_firstHitTime_iff ht₀]

/-- For `t₀ ≤ T`, `eventDeltaZero T t₀ iStar I` equals the finite intersection
`⋂ t ∈ Finset.Icc 1 t₀, (I t) ⁻¹' ({iStar}ᶜ)`. -/
theorem eventDeltaZero_eq_biInter {Ω : Type*} {T t₀ : ℕ} (ht₀ : t₀ ≤ T) {n : ℕ}
    (iStar : Fin n) (I : ℕ → Ω → Fin n) :
    eventDeltaZero T t₀ iStar I = ⋂ t ∈ Finset.Icc 1 t₀, I t ⁻¹' ({iStar}ᶜ : Set (Fin n)) := by
  ext ω; simp only [mem_eventDeltaZero_iff_forall ht₀, Set.mem_iInter, Set.mem_preimage,
    Set.mem_compl_iff, Set.mem_singleton_iff]

/-- Measurability of `eventDeltaZero T t₀ iStar I` when each `I t` is measurable. -/
theorem measurableSet_eventDeltaZero {Ω : Type*} [MeasurableSpace Ω] (T t₀ : ℕ) {n : ℕ}
    (iStar : Fin n) {I : ℕ → Ω → Fin n} (hI : ∀ t : ℕ, Measurable (I t)) :
    MeasurableSet (eventDeltaZero T t₀ iStar I) := by
  by_cases ht₀ : t₀ ≤ T
  · rw [eventDeltaZero_eq_biInter ht₀]
    exact MeasurableSet.biInter (Finset.Icc 1 t₀).countable_toSet fun t _ ↦
      (hI t) (measurableSet_singleton iStar).compl
  · have hempty : eventDeltaZero T t₀ iStar I = ∅ := by
      ext ω; simp only [mem_eventDeltaZero_iff, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (firstHitTime_le_succ T iStar _).trans (by omega)
    rw [hempty]; exact MeasurableSet.empty

/-- On `eventDeltaZero T t₀ iStar I` (with `t₀ ≤ T`), the ZoSS iterates `W t₀` and `W' t₀` trained
on datasets `S, S'` differing only at `iStar` coincide identically. -/
theorem zossIterate_eq_on_eventDeltaZero {Ω Z : Type*} {d n K T t₀ : ℕ} (ht₀ : t₀ ≤ T)
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (μ_sm : ℝ) (α : ℕ → ℝ) {S S' : Fin n → Z}
    {iStar : Fin n} (hdiff : differInOneEntry S S' iStar) (w₀ : EuclideanSpace ℝ (Fin d))
    (I : ℕ → Ω → Fin n) (U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d))
    {ω : Ω} (hω : ω ∈ eventDeltaZero T t₀ iStar I) :
    zossIterate f K μ_sm α S w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) t₀ =
      zossIterate f K μ_sm α S' w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) t₀ := by
  have havoid := (mem_eventDeltaZero_iff_forall ht₀ iStar I ω).1 hω
  suffices hgen : ∀ s : ℕ, s ≤ t₀ →
      zossIterate f K μ_sm α S w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) s =
        zossIterate f K μ_sm α S' w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) s from
    hgen t₀ le_rfl
  intro s hs
  induction s with
  | zero => rfl
  | succ r ih =>
    rw [zossIterate_succ, zossIterate_succ, ih (by omega)]
    exact congrArg (fun z ↦ zossStep f K μ_sm (α (r + 1)) z _ _)
      (hdiff (I (r + 1) ω) (havoid (r + 1) (Finset.mem_Icc.2 ⟨by omega, hs⟩)))

/-- Exact probability `P.real (eventDeltaZero T t₀ iStar I) = (1 - 1 / n) ^ t₀` when `(I t)` are
independent and uniformly distributed on `Fin n` (`1 ≤ n`) for `t₀ ≤ T`. -/
theorem prob_eventDeltaZero_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T t₀ n : ℕ} (hn : 1 ≤ n) (ht₀ : t₀ ≤ T) (iStar : Fin n)
    {I : ℕ → Ω → Fin n} (hI_meas : ∀ t : ℕ, Measurable (I t)) (hI_indep : iIndepFun I P)
    (hI_law : ∀ t ∈ Finset.Icc 1 t₀,
      HasLaw (I t) (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) P) :
    P.real (eventDeltaZero T t₀ iStar I) = (1 - 1 / (n : ℝ)) ^ t₀ := by
  rw [eventDeltaZero_eq_biInter ht₀]
  have hmeas : ∀ t ∈ Finset.Icc 1 t₀,
      MeasurableSet[(inferInstance : MeasurableSpace (Fin n)).comap (I t)]
        (I t ⁻¹' ({iStar}ᶜ : Set (Fin n))) :=
    fun t _ ↦ ⟨{iStar}ᶜ, (measurableSet_singleton iStar).compl, rfl⟩
  rw [measureReal_def, hI_indep.meas_biInter hmeas, ENNReal.toReal_prod]
  have hterm : ∀ t ∈ Finset.Icc 1 t₀,
      (P (I t ⁻¹' ({iStar}ᶜ : Set (Fin n)))).toReal = 1 - 1 / (n : ℝ) := by
    intro t ht
    rw [← Measure.map_apply (hI_meas t) (measurableSet_singleton iStar).compl,
      (hI_law t ht).map_eq, Measure.uniformOfFinset_apply]
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Finset.filter_ne']
    rw [Finset.card_erase_of_mem (Finset.mem_univ iStar), Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_sub hn,
      Nat.cast_one]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Icc]; simp

/-- Complement probability bound `P.real (eventDeltaZero T t₀ iStar I)ᶜ ≤ t₀ / n` via Bernoulli's
inequality when `(I t)` are independent and uniformly distributed on `Fin n` (`1 ≤ n`) for
`t₀ ≤ T`. -/
theorem prob_compl_eventDeltaZero_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T t₀ n : ℕ} (hn : 1 ≤ n) (ht₀ : t₀ ≤ T) (iStar : Fin n)
    {I : ℕ → Ω → Fin n} (hI_meas : ∀ t : ℕ, Measurable (I t)) (hI_indep : iIndepFun I P)
    (hI_law : ∀ t ∈ Finset.Icc 1 t₀,
      HasLaw (I t) (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) P) :
    P.real (eventDeltaZero T t₀ iStar I)ᶜ ≤ (t₀ : ℝ) / (n : ℝ) := by
  have hmeas := measurableSet_eventDeltaZero T t₀ iStar hI_meas
  rw [probReal_compl_eq_one_sub hmeas, prob_eventDeltaZero_eq hn ht₀ iStar hI_meas hI_indep hI_law]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hbern : 1 + (t₀ : ℝ) * (-(1 / (n : ℝ))) ≤ (1 + (-(1 / (n : ℝ)))) ^ t₀ :=
    one_add_mul_le_pow (by linarith [div_le_one_of_le₀ (Nat.one_le_cast.2 hn) hn_pos.le]) t₀
  have hrew1 : 1 + (-(1 / (n : ℝ))) = 1 - 1 / (n : ℝ) := by ring
  have hrew2 : 1 + (t₀ : ℝ) * (-(1 / (n : ℝ))) = 1 - (t₀ : ℝ) / (n : ℝ) := by ring
  rw [hrew1, hrew2] at hbern; linarith

private lemma isProbabilityMeasure_uniformOfFinset_univ {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) := by
  refine ⟨?_⟩; rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top n)

private lemma integral_uniformOfFinset_univ {n : ℕ} (hn : 1 ≤ n) (φ : Fin n → ℝ) :
    ∫ i : Fin n, φ i ∂(Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) =
      (1 / (n : ℝ)) * ∑ i : Fin n, φ i := by
  have hprob := isProbabilityMeasure_uniformOfFinset_univ hn
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, one_div]

private lemma sum_Ico_eq_sum_Icc {a b : ℕ} (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Ico a b, f (t + 1) = ∑ t ∈ Finset.Icc (a + 1) b, f t :=
  Finset.sum_nbij' (· + 1) (· - 1)
    (fun _ ht ↦ Finset.mem_Icc.2 ⟨by have h := (Finset.mem_Ico.1 ht).1; omega,
      (Finset.mem_Ico.1 ht).2⟩)
    (fun _ ht ↦ Finset.mem_Ico.2 ⟨by have h := (Finset.mem_Icc.1 ht).1; omega,
      by have h1 := (Finset.mem_Icc.1 ht).1; have h2 := (Finset.mem_Icc.1 ht).2; omega⟩)
    (fun _ _ ↦ by omega) (fun _ ht ↦ by have h := (Finset.mem_Icc.1 ht).1; omega) (fun _ _ ↦ rfl)

private lemma prod_Ico_eq_prod_Icc {a b : ℕ} (f : ℕ → ℝ) :
    ∏ t ∈ Finset.Ico a b, f (t + 1) = ∏ t ∈ Finset.Icc (a + 1) b, f t :=
  Finset.prod_nbij' (· + 1) (· - 1)
    (fun _ ht ↦ Finset.mem_Icc.2 ⟨by have h := (Finset.mem_Ico.1 ht).1; omega,
      (Finset.mem_Ico.1 ht).2⟩)
    (fun _ ht ↦ Finset.mem_Ico.2 ⟨by have h := (Finset.mem_Icc.1 ht).1; omega,
      by have h1 := (Finset.mem_Icc.1 ht).1; have h2 := (Finset.mem_Icc.1 ht).2; omega⟩)
    (fun _ _ ↦ by omega) (fun _ ht ↦ by have h := (Finset.mem_Icc.1 ht).1; omega) (fun _ _ ↦ rfl)

private lemma step_multiplier_nonneg {n d K : ℕ} (hn : 1 ≤ n)
    {η α β : ℝ} (hη : 1 ≤ η) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ η + α * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) +
      (1 / (n : ℝ)) * (1 - η - α * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hA_ge : 1 ≤ η + α * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) := by
    have hterm : 0 ≤ α * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) := by positivity
    linarith
  have h1n : 0 ≤ 1 - 1 / (n : ℝ) := by
    linarith [div_le_one_of_le₀ (Nat.one_le_cast.2 hn) hn_pos.le]
  have hrew : η + α * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) +
      (1 / (n : ℝ)) * (1 - η - α * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) =
      (1 - 1 / (n : ℝ)) * (η + α * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) +
        1 / (n : ℝ) := by ring
  rw [hrew]; nlinarith

private lemma condExp_norm_zossIterate_succ_le {Ω : Type*} {mPast : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Type*}
    {d n K : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm α_next η_next : ℝ}
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z)) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (hα : 0 ≤ α_next) {S S' : Fin n → Z} {iStar : Fin n}
    (hdiff : differInOneEntry S S' iStar) {W_prev W'_prev : Ω → EuclideanSpace ℝ (Fin d)}
    {I_next : Ω → Fin n} {U_next : Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hI_meas : Measurable I_next) (hU_meas : ∀ k : Fin K, Measurable (U_next k))
    (hIU_indep : IndepFun I_next (fun ω (k : Fin K) ↦ U_next k ω) P)
    (hUk_indep : iIndepFun (fun (k : Fin K) ω ↦ U_next k ω) P)
    (hI_law : HasLaw I_next (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) P)
    (hU_law : ∀ k : Fin K, HasLaw (U_next k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hsame : ∀ z : Z, ∀ w w' : EuclideanSpace ℝ (Fin d),
      ∫ ω, ‖zossStep f K μ_sm α_next z (fun k ↦ U_next k ω) w -
        zossStep f K μ_sm α_next z (fun k ↦ U_next k ω) w'‖ ∂P ≤
        (η_next + α_next * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) * β) * ‖w - w'‖ +
          μ_sm * β * α_next * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2))
    (hint_next : Integrable (fun ω ↦
      ‖zossStep f K μ_sm α_next (S (I_next ω)) (fun k ↦ U_next k ω) (W_prev ω) -
        zossStep f K μ_sm α_next (S' (I_next ω)) (fun k ↦ U_next k ω) (W'_prev ω)‖) P)
    (hmPast : mPast ≤ mΩ) (hW_meas : Measurable[mPast] W_prev)
    (hW'_meas : Measurable[mPast] W'_prev)
    (hindep_past : @Indep Ω
      (MeasurableSpace.comap (fun ω ↦ (I_next ω, fun k ↦ U_next k ω)) inferInstance) mPast mΩ P) :
    P[fun ω ↦
        ‖zossStep f K μ_sm α_next (S (I_next ω)) (fun k ↦ U_next k ω) (W_prev ω) -
          zossStep f K μ_sm α_next (S' (I_next ω)) (fun k ↦ U_next k ω) (W'_prev ω)‖ |
        mPast] ≤ᵐ[P]
      fun ω ↦
        (η_next + α_next * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) + (1 / (n : ℝ)) *
          (1 - η_next - α_next * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)))) *
          ‖W_prev ω - W'_prev ω‖ +
        α_next * ((2 * L / (n : ℝ)) * gammaKd d K + μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) := by
  have hf_cont : ∀ z : Z, Continuous fun w ↦ f w z := fun z ↦ (hsmooth z).continuous
  let X : Ω → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun ω ↦ (W_prev ω, W'_prev ω)
  let Y : Ω → Fin n × (Fin K → EuclideanSpace ℝ (Fin d)) := fun ω ↦ (I_next ω, fun k ↦ U_next k ω)
  have hY_meas : Measurable Y := hI_meas.prodMk (measurable_pi_iff.2 hU_meas)
  let Ψ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (Fin n × (Fin K → EuclideanSpace ℝ (Fin d))) → ℝ :=
    fun p ↦ ‖zossStep f K μ_sm α_next (S p.2.1) p.2.2 p.1.1 -
      zossStep f K μ_sm α_next (S' p.2.1) p.2.2 p.1.2‖
  have hΨ_cont : Continuous Ψ :=
    (((continuous_zossStep_prod f hf_cont μ_sm α_next S).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub
      ((continuous_zossStep_prod f hf_cont μ_sm α_next S').comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).norm
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hmPast (hW_meas.prodMk hW'_meas) hY_meas hindep_past hΨ_cont.stronglyMeasurable hint_next
  let ν_I : Measure (Fin n) := Measure.uniformOfFinset (Finset.univ : Finset (Fin n))
  have hν_I_prob : IsProbabilityMeasure ν_I := isProbabilityMeasure_uniformOfFinset_univ hn
  let ν_U : Measure (Fin K → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  have hν_U_prob : IsProbabilityMeasure ν_U := inferInstance
  have hU_map : P.map (fun ω (k : Fin K) ↦ U_next k ω) = ν_U := by
    rw [hUk_indep.map_fun_eq_pi_map fun k ↦ (hU_law k).aemeasurable]
    exact congrArg Measure.pi (funext fun k ↦ (hU_law k).map_eq)
  have hU_joint_law : HasLaw (fun ω (k : Fin K) ↦ U_next k ω) ν_U P :=
    ⟨(measurable_pi_iff.2 hU_meas).aemeasurable, hU_map⟩
  have hY_map : P.map Y = ν_I.prod ν_U := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map
      hI_meas.aemeasurable (measurable_pi_iff.2 hU_meas).aemeasurable).1 hIU_indep,
      hI_law.map_eq, hU_map]
  set R_next : ℝ := η_next + α_next * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) +
    (1 / (n : ℝ)) * (1 - η_next - α_next * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)))
  set C₀ : ℝ := (2 * L / (n : ℝ)) * gammaKd d K + μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)
  have hpoint_bound : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ∫ y, Ψ (p, y) ∂(ν_I.prod ν_U) ≤ R_next * ‖p.1 - p.2‖ + α_next * C₀ := by
    intro p
    have hΨ_int : Integrable
        (fun y : Fin n × (Fin K → EuclideanSpace ℝ (Fin d)) ↦ Ψ (p, y)) (ν_I.prod ν_U) := by
      have haesm : AEStronglyMeasurable
          (fun y : Fin n × (Fin K → EuclideanSpace ℝ (Fin d)) ↦ Ψ (p, y)) (ν_I.prod ν_U) :=
        (hΨ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      have hy_sq : ∀ k : Fin K, Integrable
          (fun y : Fin n × (Fin K → EuclideanSpace ℝ (Fin d)) ↦ ‖y.2 k‖ ^ 2) (ν_I.prod ν_U) :=
        fun k ↦ ((measurePreserving_eval
          (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) k).comp_hasLaw
          measurePreserving_snd.hasLaw).integrable_fun_comp
          (ProbabilityTheory.integrable_norm_pow_stdGaussian 2)
      have hdom : Integrable (fun y : Fin n × (Fin K → EuclideanSpace ℝ (Fin d)) ↦
          ‖p.1 - p.2‖ + (2 * |α_next| * (L / (K : ℝ))) * ∑ k : Fin K, ‖y.2 k‖ ^ 2)
          (ν_I.prod ν_U) :=
        (integrable_const ‖p.1 - p.2‖).add
          ((integrable_finsetSum Finset.univ fun k _ ↦ hy_sq k).const_mul _)
      refine hdom.mono' haesm (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_zossStep_sub_le_of_lipschitz hL hμ α_next (S y.1) (S' y.1) p.1 p.2 y.2
    rw [integral_prod _ hΨ_int]
    set φ : Fin n → ℝ := fun i ↦ ∫ u, Ψ (p, (i, u)) ∂ν_U
    rw [integral_uniformOfFinset_univ hn φ]
    set A : ℝ := η_next + α_next * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) * β
    set M : ℝ := μ_sm * β * α_next * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)
    have hφ_ne : ∀ i ∈ Finset.univ.erase iStar, φ i ≤ A * ‖p.1 - p.2‖ + M := by
      intro i hi; have hSi : S' i = S i := (hdiff i (Finset.mem_erase.1 hi).1).symm
      dsimp only [φ, Ψ]; simp_rw [hSi]
      have hc := continuous_zossStep_prod (K := K) f hf_cont μ_sm α_next S
      have hcont_u : Continuous (fun u : Fin K → EuclideanSpace ℝ (Fin d) ↦
          ‖zossStep f K μ_sm α_next (S i) u p.1 - zossStep f K μ_sm α_next (S i) u p.2‖) :=
        ((hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).sub
          (hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).norm
      have hcomp := hU_joint_law.integral_comp hcont_u.aestronglyMeasurable
      simp only [Function.comp_apply] at hcomp; rw [← hcomp]; exact hsame (S i) p.1 p.2
    have hφ_eq : φ iStar ≤ ‖p.1 - p.2‖ + 2 * α_next * L * gammaKd d K + M :=
      lemma2_zoss_growth_recursion_diff hd hK (hsmooth (S iStar)) (hsmooth (S' iStar))
        hL_nn (hL (S iStar)) (hL (S' iStar)) hμ hα (iIndepFun_pi fun _ ↦ aemeasurable_id)
        (fun k ↦ (measurePreserving_eval
          (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) k).hasLaw) p.1 p.2
    have hsum_erase : ∑ i ∈ Finset.univ.erase iStar, φ i ≤
        ((n : ℝ) - 1) * (A * ‖p.1 - p.2‖ + M) := by
      have hle := Finset.sum_le_sum hφ_ne
      rwa [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ iStar), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one] at hle
    rw [← Finset.add_sum_erase Finset.univ φ (Finset.mem_univ iStar)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have htot : φ iStar + ∑ i ∈ Finset.univ.erase iStar, φ i ≤
        (1 + ((n : ℝ) - 1) * A) * ‖p.1 - p.2‖ + 2 * α_next * L * gammaKd d K + (n : ℝ) * M := by
      linarith
    refine (mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))).trans_eq ?_
    dsimp only [R_next, C₀, A, M]; field_simp; ring
  refine hce.mono fun ω hω ↦ ?_
  change P[fun ω' ↦ Ψ (X ω', Y ω') | mPast] ω ≤ _; rw [hω, hY_map]; exact hpoint_bound (X ω)

/-- **General Conditional Stability Recurrence Bridge for Single-Query ZoSS:**
for datasets `S, S'` differing only at `iStar`, under i.i.d. uniform index draws `I t` and i.i.d.
`stdGaussian` perturbations `U t k` across steps `1 ≤ t ≤ T` (`t₀ ≤ T`), if each step `t` satisfies
the same-index expected step expansion bound with factor `η t ≥ 1`, then the conditional expected
iterate discrepancy `E[‖W_T - W'_T‖ | ℰ_{δ_{t₀}}]` satisfies the linear recurrence unrolling
bound. -/
theorem cond_zossIterate_norm_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Type*} {d n K T t₀ : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hK : 1 ≤ K) (ht₀ : t₀ ≤ T) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm : ℝ}
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z)) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) {α η : ℕ → ℝ} (hα : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ α t)
    (hη : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 ≤ η t) {S S' : Fin n → Z} {iStar : Fin n}
    (hdiff : differInOneEntry S S' iStar) (w₀ : EuclideanSpace ℝ (Fin d)) {I : ℕ → Ω → Fin n}
    {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)} (hI_meas : ∀ t : ℕ, Measurable (I t))
    (hU_meas : ∀ t : ℕ, ∀ k : Fin K, Measurable (U t k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (I t ω, fun k ↦ U t k ω)) P)
    (hIU_indep : ∀ t ∈ Finset.Icc (t₀ + 1) T, IndepFun (I t) (fun ω (k : Fin K) ↦ U t k ω) P)
    (hUk_indep : ∀ t ∈ Finset.Icc (t₀ + 1) T, iIndepFun (fun (k : Fin K) ω ↦ U t k ω) P)
    (hI_law : ∀ t ∈ Finset.Icc (t₀ + 1) T,
      HasLaw (I t) (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      HasLaw (U t k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hsame : ∀ t ∈ Finset.Icc (t₀ + 1) T, ∀ z : Z, ∀ w w' : EuclideanSpace ℝ (Fin d),
      ∫ ω, ‖zossStep f K μ_sm (α t) z (fun k ↦ U t k ω) w -
        zossStep f K μ_sm (α t) z (fun k ↦ U t k ω) w'‖ ∂P ≤
        (η t + α t * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) * β) * ‖w - w'‖ +
          μ_sm * β * α t * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) :
    ∫ ω, ‖zossIterate f K μ_sm α S w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T -
        zossIterate f K μ_sm α S' w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T‖
        ∂(P[|eventDeltaZero T t₀ iStar I]) ≤
      ((2 * L / (n : ℝ)) * gammaKd d K + μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) *
        ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
          (η j + α j * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) + (1 / (n : ℝ)) *
            (1 - η j - α j * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)))) := by
  set E₀ : Set Ω := eventDeltaZero T t₀ iStar I
  set W : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ zossIterate f K μ_sm α S w₀ (fun s ↦ I s ω) (fun s k ↦ U s k ω) t
  set W' : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ zossIterate f K μ_sm α S' w₀ (fun s ↦ I s ω) (fun s k ↦ U s k ω) t
  set R : ℕ → ℝ := fun j ↦ η j + α j * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) +
    (1 / (n : ℝ)) * (1 - η j - α j * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)))
  set C₀ : ℝ := (2 * L / (n : ℝ)) * gammaKd d K + μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)
  have hβ_nn : 0 ≤ β := (hsmooth (S ⟨0, hn⟩)).nonneg
  have hγ_nn : 0 ≤ gammaKd d K := by rw [gammaKd_apply]; positivity
  have hC₀_nn : 0 ≤ C₀ := add_nonneg
    (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hL_nn) (Nat.cast_nonneg n)) hγ_nn)
    (mul_nonneg (mul_nonneg hμ.le hβ_nn) (Real.rpow_nonneg (by positivity) _))
  have hR_nn : ∀ j ∈ Finset.Icc (t₀ + 1) T, 0 ≤ R j := fun j hj ↦
    step_multiplier_nonneg hn (hη j hj) (hα j hj) hβ_nn
  have hrhs_nn : 0 ≤ C₀ * ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T, R j := by
    refine mul_nonneg hC₀_nn (Finset.sum_nonneg fun t ht ↦
      mul_nonneg (hα t ht) (Finset.prod_nonneg fun j hj ↦ ?_))
    have ht1 := (Finset.mem_Icc.1 ht).1
    have hj1 := (Finset.mem_Icc.1 hj).1
    exact hR_nn j (Finset.mem_Icc.2 ⟨by omega, (Finset.mem_Icc.1 hj).2⟩)
  by_cases hPE₀ : P E₀ = 0
  · rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.2 hPE₀, smul_zero, integral_zero_measure]
    exact hrhs_nn
  · have hf_cont : ∀ z : Z, Continuous fun w ↦ f w z := fun z ↦ (hsmooth z).continuous
    have hW_int : ∀ t : ℕ, t ≤ T → Integrable (fun ω ↦ ‖W t ω - W' t ω‖) P := fun t ht ↦
      integrable_zossIterate_norm_sub hsmooth hL hμ α S S' w₀ w₀ I U
        hI_meas hU_meas t fun s hs k ↦ hU_law s (Finset.Icc_subset_Icc_right ht hs) k
    let stepRV : ℕ → Ω → Fin n × (Fin K → EuclideanSpace ℝ (Fin d)) :=
      fun s ω ↦ (I s ω, fun k ↦ U s k ω)
    have hstep_meas : ∀ s : ℕ, Measurable (stepRV s) :=
      fun s ↦ (hI_meas s).prodMk (measurable_pi_iff.2 (hU_meas s))
    let mStep : ℕ → MeasurableSpace Ω := fun s ↦ MeasurableSpace.comap (stepRV s) inferInstance
    have hmStep_le : ∀ s : ℕ, mStep s ≤ mΩ := fun s ↦ (hstep_meas s).comap_le
    let ℱ : ℕ → MeasurableSpace Ω := fun t ↦ ⨆ s ∈ (Finset.Icc 1 t : Set ℕ), mStep s
    have hℱ_le : ∀ t : ℕ, ℱ t ≤ mΩ := fun t ↦ iSup₂_le fun s _ ↦ hmStep_le s
    have hstep_self : ∀ s : ℕ, Measurable[mStep s] (stepRV s) :=
      fun _ ↦ measurable_iff_comap_le.2 le_rfl
    have hI_ℱ : ∀ s t : ℕ, 1 ≤ s → s ≤ t → Measurable[ℱ t] (I s) := fun s t h1 hst ↦
      (measurable_fst.comp (hstep_self s)).mono
        (le_iSup₂_of_le s (Finset.mem_Icc.2 ⟨h1, hst⟩) le_rfl) le_rfl
    have hU_ℱ : ∀ s t : ℕ, 1 ≤ s → s ≤ t → ∀ k : Fin K, Measurable[ℱ t] (U s k) :=
      fun s t h1 hst k ↦ (((measurable_pi_apply k).comp measurable_snd).comp (hstep_self s)).mono
        (le_iSup₂_of_le s (Finset.mem_Icc.2 ⟨h1, hst⟩) le_rfl) le_rfl
    have hW_meas_ℱ : ∀ S₀ : Fin n → Z, ∀ t : ℕ, Measurable[ℱ t]
        (fun ω ↦ zossIterate f K μ_sm α S₀ w₀ (fun s ↦ I s ω) (fun s k ↦ U s k ω) t) :=
      fun S₀ t ↦ measurable_zossIterate_of_continuous_le hf_cont μ_sm α S₀ w₀ t
        (fun s hs ↦ hI_ℱ s t (Finset.mem_Icc.1 hs).1 (Finset.mem_Icc.1 hs).2)
        (fun s hs k ↦ hU_ℱ s t (Finset.mem_Icc.1 hs).1 (Finset.mem_Icc.1 hs).2 k)
    have hE₀_ℱ : ∀ t : ℕ, t₀ ≤ t → MeasurableSet[ℱ t] E₀ := by
      intro t ht; dsimp only [E₀]; rw [eventDeltaZero_eq_biInter ht₀]
      refine MeasurableSet.biInter (Finset.Icc 1 t₀).countable_toSet fun s hs ↦ ?_
      have hs_icc := Finset.mem_Icc.1 hs
      exact (hI_ℱ s t hs_icc.1 (hs_icc.2.trans ht)) (measurableSet_singleton iStar).compl
    have hindep_step : ∀ t : ℕ, @Indep Ω (mStep (t + 1)) (ℱ t) mΩ P := fun t ↦ by
      have hdisj : Disjoint ({t + 1} : Set ℕ) (Finset.Icc 1 t : Set ℕ) := by
        rw [Set.disjoint_left]; intro x hx1 hx2
        rw [Set.mem_singleton_iff] at hx1; rw [Finset.mem_coe, Finset.mem_Icc] at hx2; omega
      have hind := indep_iSup_of_disjoint hmStep_le hstep_indep.iIndep hdisj
      rwa [_root_.iSup_singleton] at hind
    let x : ℕ → ℝ := fun t ↦ ∫ ω in E₀, ‖W t ω - W' t ω‖ ∂P
    have hrec_step : ∀ t ∈ Finset.Ico t₀ T,
        x (t + 1) ≤ R (t + 1) * x t + (α (t + 1) * C₀) * P.real E₀ := by
      intro t ht_ico; have ht_bounds := Finset.mem_Ico.1 ht_ico
      have ht_mem : t + 1 ∈ Finset.Icc (t₀ + 1) T := Finset.mem_Icc.2 ⟨by omega, ht_bounds.2⟩
      have ht1_1T : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨by omega, ht_bounds.2⟩
      have hce_ae := @condExp_norm_zossIterate_succ_le Ω (ℱ t) mΩ P _ Z d n K hd hn hK f g
        β L μ_sm (α (t + 1)) (η (t + 1)) hsmooth hL_nn hL hμ (hα (t + 1) ht_mem) S S' iStar
        hdiff (W t) (W' t) (I (t + 1)) (U (t + 1)) (hI_meas (t + 1)) (hU_meas (t + 1))
        (hIU_indep (t + 1) ht_mem) (hUk_indep (t + 1) ht_mem) (hI_law (t + 1) ht_mem)
        (fun k ↦ hU_law (t + 1) ht1_1T k) (hsame (t + 1) ht_mem) (hW_int (t + 1) (by omega))
        (hℱ_le t) (hW_meas_ℱ S t) (hW_meas_ℱ S' t) (hindep_step t)
      have hce_int : Integrable (P[fun ω ↦ ‖W (t + 1) ω - W' (t + 1) ω‖ | ℱ t]) P :=
        integrable_condExp
      have hbound_int :
          Integrable (fun ω ↦ R (t + 1) * ‖W t ω - W' t ω‖ + α (t + 1) * C₀) P :=
        ((hW_int t (by omega)).const_mul (R (t + 1))).add (integrable_const (α (t + 1) * C₀))
      have hmono := integral_mono_ae (hce_int.integrableOn (s := E₀))
        (hbound_int.integrableOn (s := E₀)) (ae_restrict_of_ae hce_ae)
      rwa [setIntegral_condExp (hℱ_le t) (hW_int (t + 1) (by omega)) (hE₀_ℱ t ht_bounds.1),
        integral_add ((hW_int t (by omega)).const_mul (R (t + 1))).integrableOn
          (integrable_const (α (t + 1) * C₀)).integrableOn,
        integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (P.real E₀)] at hmono
    have hx₀ : x t₀ = 0 := setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by
      simp only [W, W', zossIterate_eq_on_eventDeltaZero ht₀ f μ_sm α hdiff w₀ I U hω,
        sub_self, norm_zero]
    let a_step : ℕ → ℝ := fun j ↦ if hj : j ∈ Finset.Ico t₀ T then R (j + 1) else 0
    have ha_nn : ∀ j : ℕ, 0 ≤ a_step j := fun j ↦ by
      dsimp only [a_step]; by_cases hj : j ∈ Finset.Ico t₀ T
      · have hj1 := (Finset.mem_Ico.1 hj).1; rw [dite_eq_left hj]
        exact hR_nn (j + 1) (Finset.mem_Icc.2 ⟨by omega, (Finset.mem_Ico.1 hj).2⟩)
      · rw [dite_eq_right hj]
    have hx_rec : ∀ t ∈ Finset.Ico t₀ T,
        x (t + 1) ≤ a_step t * x t + (α (t + 1) * C₀) * P.real E₀ := fun t ht ↦ by
      dsimp only [a_step]; rw [dite_eq_left ht]; exact hrec_step t ht
    have hunroll := Optimization.unroll_linear_recurrence_Ico_zero ha_nn hx_rec ht₀ hx₀
    have hsum_eq :
        (∑ t ∈ Finset.Ico t₀ T, ((α (t + 1) * C₀) * P.real E₀) *
          ∏ j ∈ Finset.Ico (t + 1) T, a_step j) =
        P.real E₀ * (C₀ * ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T, R j) := by
      have hterm : ∀ t ∈ Finset.Ico t₀ T,
          ((α (t + 1) * C₀) * P.real E₀) * ∏ j ∈ Finset.Ico (t + 1) T, a_step j =
            P.real E₀ * (C₀ * (α (t + 1) * ∏ j ∈ Finset.Icc ((t + 1) + 1) T, R j)) := fun t ht ↦ by
        have ht1 := (Finset.mem_Ico.1 ht).1
        have hcongr :
            ∏ j ∈ Finset.Ico (t + 1) T, a_step j = ∏ j ∈ Finset.Ico (t + 1) T, R (j + 1) :=
          Finset.prod_congr rfl fun j hj ↦ by
            have hj1 := (Finset.mem_Ico.1 hj).1
            exact dite_eq_left (Finset.mem_Ico.2 ⟨by omega, (Finset.mem_Ico.1 hj).2⟩)
        rw [hcongr, prod_Ico_eq_prod_Icc]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_Ico_eq_sum_Icc (fun s ↦ α s * ∏ j ∈ Finset.Icc (s + 1) T, R j)]
    have hxT := hunroll.trans_eq hsum_eq
    have hPE₀_pos : 0 < P.real E₀ := ENNReal.toReal_pos hPE₀ (measure_ne_top P E₀)
    have hcond_eq : ∫ ω, ‖W T ω - W' T ω‖ ∂(P[|E₀]) = (P.real E₀)⁻¹ * x T := by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, measureReal_def,
        smul_eq_mul]
    rw [hcond_eq]
    refine (mul_le_mul_of_nonneg_left hxT (inv_nonneg.2 hPE₀_pos.le)).trans_eq ?_
    rw [← mul_assoc, inv_mul_cancel₀ hPE₀_pos.ne', one_mul]

/-- Canonical single-step product probability measure on
`Fin n × (Fin K → EuclideanSpace ℝ (Fin d))` combining uniform index sampling on `Fin n` with
`K` i.i.d. `stdGaussian` perturbation vectors. -/
def zossStepMeasure (n d K : ℕ) : Measure (Fin n × (Fin K → EuclideanSpace ℝ (Fin d))) :=
  (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))).prod
    (Measure.pi fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- Defining equation for `zossStepMeasure`. -/
theorem zossStepMeasure_def (n d K : ℕ) : zossStepMeasure n d K =
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))).prod
      (Measure.pi fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := rfl

/-- When `1 ≤ n`, `zossStepMeasure n d K` is a probability measure. -/
theorem isProbabilityMeasure_zossStepMeasure {n d K : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (zossStepMeasure n d K) := by
  have h1 := isProbabilityMeasure_uniformOfFinset_univ hn; rw [zossStepMeasure_def]; infer_instance

/-- Canonical `T`-step trajectory probability measure on
`Fin T → (Fin n × (Fin K → EuclideanSpace ℝ (Fin d)))` for single-query ZoSS. -/
def zossTrajectoryMeasure (T n d K : ℕ) :
    Measure (Fin T → (Fin n × (Fin K → EuclideanSpace ℝ (Fin d)))) :=
  Measure.pi fun _ : Fin T ↦ zossStepMeasure n d K

/-- Defining equation for `zossTrajectoryMeasure`. -/
theorem zossTrajectoryMeasure_def (T n d K : ℕ) :
    zossTrajectoryMeasure T n d K = Measure.pi fun _ : Fin T ↦ zossStepMeasure n d K := rfl

/-- When `1 ≤ n`, `zossTrajectoryMeasure T n d K` is a probability measure. -/
theorem isProbabilityMeasure_zossTrajectoryMeasure {T n d K : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (zossTrajectoryMeasure T n d K) := by
  have h1 := isProbabilityMeasure_zossStepMeasure (d := d) (K := K) hn
  rw [zossTrajectoryMeasure_def]; infer_instance

/-- Canonical step-`t` sample index projection on `Fin T → (Fin n × (Fin K → E))` for `1 ≤ n`. -/
def zossTrajIndex {T n d K : ℕ} (hn : 1 ≤ n) (t : ℕ)
    (ω : Fin T → (Fin n × (Fin K → EuclideanSpace ℝ (Fin d)))) : Fin n :=
  if _ : 1 ≤ t ∧ t ≤ T then (ω ⟨t - 1, by omega⟩).1 else ⟨0, hn⟩

/-- Defining equation for `zossTrajIndex`. -/
theorem zossTrajIndex_def {T n d K : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    zossTrajIndex (T := T) (d := d) (K := K) hn t =
      fun ω ↦ if _ : 1 ≤ t ∧ t ≤ T then (ω ⟨t - 1, by omega⟩).1 else ⟨0, hn⟩ := rfl

/-- Evaluation of `zossTrajIndex`. -/
@[simp, grind =]
theorem zossTrajIndex_apply {T n d K : ℕ} (hn : 1 ≤ n) (t : ℕ)
    (ω : Fin T → (Fin n × (Fin K → EuclideanSpace ℝ (Fin d)))) : zossTrajIndex hn t ω =
      if _ : 1 ≤ t ∧ t ≤ T then (ω ⟨t - 1, by omega⟩).1 else ⟨0, hn⟩ := rfl

/-- Canonical step-`t`, query-`k` Gaussian direction projection on
`Fin T → (Fin n × (Fin K → EuclideanSpace ℝ (Fin d)))`. -/
def zossTrajDir {T n d K : ℕ} (t : ℕ) (k : Fin K)
    (ω : Fin T → (Fin n × (Fin K → EuclideanSpace ℝ (Fin d)))) : EuclideanSpace ℝ (Fin d) :=
  if _ : 1 ≤ t ∧ t ≤ T then (ω ⟨t - 1, by omega⟩).2 k else 0

/-- Defining equation for `zossTrajDir`. -/
theorem zossTrajDir_def {T n d K : ℕ} (t : ℕ) (k : Fin K) :
    zossTrajDir (T := T) (n := n) (d := d) t k =
      fun ω ↦ if _ : 1 ≤ t ∧ t ≤ T then (ω ⟨t - 1, by omega⟩).2 k else 0 := rfl

/-- Evaluation of `zossTrajDir`. -/
@[simp, grind =]
theorem zossTrajDir_apply {T n d K : ℕ} (t : ℕ) (k : Fin K)
    (ω : Fin T → (Fin n × (Fin K → EuclideanSpace ℝ (Fin d)))) :
    zossTrajDir t k ω = if _ : 1 ≤ t ∧ t ≤ T then (ω ⟨t - 1, by omega⟩).2 k else 0 := rfl

/-- Measurability of `zossTrajIndex hn t`. -/
theorem measurable_zossTrajIndex {T n d K : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    Measurable (zossTrajIndex (T := T) (d := d) (K := K) hn t) := by
  by_cases ht : 1 ≤ t ∧ t ≤ T
  · have heq : zossTrajIndex (T := T) (d := d) (K := K) hn t =
        fun ω ↦ (ω ⟨t - 1, by omega⟩).1 := funext fun ω ↦ dite_eq_left ht
    rw [heq]; exact measurable_fst.comp (measurable_pi_apply _)
  · have heq : zossTrajIndex (T := T) (d := d) (K := K) hn t = fun _ ↦ ⟨0, hn⟩ :=
      funext fun ω ↦ dite_eq_right ht
    rw [heq]; exact measurable_const

/-- Measurability of `zossTrajDir t k`. -/
theorem measurable_zossTrajDir {T n d K : ℕ} (t : ℕ) (k : Fin K) :
    Measurable (zossTrajDir (T := T) (n := n) (d := d) t k) := by
  by_cases ht : 1 ≤ t ∧ t ≤ T
  · have heq : zossTrajDir (T := T) (n := n) (d := d) t k =
        fun ω ↦ (ω ⟨t - 1, by omega⟩).2 k := funext fun ω ↦ dite_eq_left ht
    rw [heq]; exact (measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply _))
  · have heq : zossTrajDir (T := T) (n := n) (d := d) t k = fun _ ↦ 0 :=
      funext fun ω ↦ dite_eq_right ht
    rw [heq]; exact measurable_const

private lemma map_zossTrajDir {T n d K : ℕ} (hn : 1 ≤ n) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    (zossTrajectoryMeasure T n d K).map
        (fun ω (k : Fin K) ↦ zossTrajDir (T := T) (n := n) (d := d) t k ω) =
      Measure.pi fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have ht' : 1 ≤ t ∧ t ≤ T := Finset.mem_Icc.1 ht
  have hprob_I := isProbabilityMeasure_uniformOfFinset_univ hn
  have hprob_step := isProbabilityMeasure_zossStepMeasure (d := d) (K := K) hn
  have heq : (fun ω (k : Fin K) ↦ zossTrajDir (T := T) (n := n) (d := d) t k ω) =
      Prod.snd ∘ (fun ω : Fin T → (Fin n × (Fin K → EuclideanSpace ℝ (Fin d))) ↦
        ω ⟨t - 1, by omega⟩) := funext fun ω ↦ funext fun k ↦ dite_eq_left ht'
  rw [heq, zossTrajectoryMeasure_def]
  exact ((measurePreserving_snd : MeasurePreserving
    (Prod.snd : Fin n × (Fin K → EuclideanSpace ℝ (Fin d)) → _)
    (zossStepMeasure n d K) _).comp
    (measurePreserving_eval (fun _ : Fin T ↦ zossStepMeasure n d K) ⟨t - 1, by omega⟩)).map_eq

/-- For `t ∈ Finset.Icc 1 T`, `zossTrajIndex hn t` has uniform law on `Fin n` under
`zossTrajectoryMeasure T n d K`. -/
theorem hasLaw_zossTrajIndex {T n d K : ℕ} (hn : 1 ≤ n) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    HasLaw (zossTrajIndex (T := T) (d := d) (K := K) hn t)
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))
      (zossTrajectoryMeasure T n d K) := by
  have ht' : 1 ≤ t ∧ t ≤ T := Finset.mem_Icc.1 ht
  have hprob := isProbabilityMeasure_zossStepMeasure (d := d) (K := K) hn
  have heq : zossTrajIndex (T := T) (d := d) (K := K) hn t =
      Prod.fst ∘ (fun ω : Fin T → (Fin n × (Fin K → EuclideanSpace ℝ (Fin d))) ↦
        ω ⟨t - 1, by omega⟩) := funext fun ω ↦ dite_eq_left ht'
  rw [heq, zossTrajectoryMeasure_def]
  exact (measurePreserving_fst.comp
    (measurePreserving_eval (fun _ : Fin T ↦ zossStepMeasure n d K) ⟨t - 1, by omega⟩)).hasLaw

/-- For `t ∈ Finset.Icc 1 T` and `k : Fin K`, `zossTrajDir t k` has law
`stdGaussian (EuclideanSpace ℝ (Fin d))` under `zossTrajectoryMeasure T n d K`. -/
theorem hasLaw_zossTrajDir {T n d K : ℕ} (hn : 1 ≤ n) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (k : Fin K) :
    HasLaw (zossTrajDir (T := T) (n := n) (d := d) t k)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (zossTrajectoryMeasure T n d K) := by
  have hprob_U : IsProbabilityMeasure
      (Measure.pi fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := inferInstance
  have heq : zossTrajDir (T := T) (n := n) (d := d) t k =
      (fun u : Fin K → EuclideanSpace ℝ (Fin d) ↦ u k) ∘
        (fun ω (j : Fin K) ↦ zossTrajDir (T := T) (n := n) (d := d) t j ω) := rfl
  rw [heq]
  have hmp := measurePreserving_eval (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) k
  exact hmp.hasLaw.comp
    ⟨(measurable_pi_iff.2 (measurable_zossTrajDir t)).aemeasurable, map_zossTrajDir hn ht⟩

/-- Within each step `t ∈ Finset.Icc 1 T`, the `K` Gaussian perturbation vectors
`k ↦ zossTrajDir t k` are mutually independent under `zossTrajectoryMeasure T n d K`. -/
theorem iIndepFun_zossTrajDir {T n d K : ℕ} (hn : 1 ≤ n) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    iIndepFun (fun (k : Fin K) ω ↦ zossTrajDir (T := T) (n := n) (d := d) t k ω)
      (zossTrajectoryMeasure T n d K) := by
  have hprob_traj := isProbabilityMeasure_zossTrajectoryMeasure (T := T) (d := d) (K := K) hn
  rw [iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (measurable_zossTrajDir t k).aemeasurable]
  have hpi : (fun k : Fin K ↦ (zossTrajectoryMeasure T n d K).map
      (zossTrajDir (T := T) (n := n) (d := d) t k)) =
      fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    funext fun k ↦ (hasLaw_zossTrajDir hn ht k).map_eq
  rw [hpi, map_zossTrajDir hn ht]

/-- Within each step `t ∈ Finset.Icc 1 T`, `zossTrajIndex hn t` and `zossTrajDir t` are
independent under `zossTrajectoryMeasure T n d K`. -/
theorem indepFun_zossTrajIndex_zossTrajDir {T n d K : ℕ} (hn : 1 ≤ n)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    IndepFun (zossTrajIndex (T := T) (d := d) (K := K) hn t)
      (fun ω (k : Fin K) ↦ zossTrajDir t k ω) (zossTrajectoryMeasure T n d K) := by
  have ht' : 1 ≤ t ∧ t ≤ T := Finset.mem_Icc.1 ht
  have hprob_I := isProbabilityMeasure_uniformOfFinset_univ hn
  have hprob_step := isProbabilityMeasure_zossStepMeasure (d := d) (K := K) hn
  have hprob_traj := isProbabilityMeasure_zossTrajectoryMeasure (T := T) (d := d) (K := K) hn
  have hprob_U : IsProbabilityMeasure
      (Measure.pi fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := inferInstance
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_zossTrajIndex hn t).aemeasurable
    (measurable_pi_iff.2 (measurable_zossTrajDir t)).aemeasurable]
  have heq_pair :
      (fun ω ↦ (zossTrajIndex (T := T) (d := d) (K := K) hn t ω, fun k ↦ zossTrajDir t k ω)) =
      fun ω ↦ ω ⟨t - 1, by omega⟩ :=
    funext fun ω ↦ Prod.ext (dite_eq_left ht') (funext fun k ↦ dite_eq_left ht')
  rw [heq_pair, (hasLaw_zossTrajIndex hn ht).map_eq, map_zossTrajDir hn ht, ← zossStepMeasure_def,
    zossTrajectoryMeasure_def,
    (measurePreserving_eval (fun _ : Fin T ↦ zossStepMeasure n d K) ⟨t - 1, by omega⟩).map_eq]

/-- Across all steps `t : ℕ`, the joint step random variables
`t ↦ (zossTrajIndex hn t, fun k ↦ zossTrajDir t k)` are mutually independent under
`zossTrajectoryMeasure T n d K`. -/
theorem iIndepFun_zossTrajStep {T n d K : ℕ} (hn : 1 ≤ n) :
    iIndepFun (fun t : ℕ ↦ fun ω ↦
        (zossTrajIndex (T := T) (d := d) (K := K) hn t ω, fun k ↦ zossTrajDir t k ω))
      (zossTrajectoryMeasure T n d K) := by
  have hprob_step := isProbabilityMeasure_zossStepMeasure (d := d) (K := K) hn
  have hprob_traj := isProbabilityMeasure_zossTrajectoryMeasure (T := T) (d := d) (K := K) hn
  set P := zossTrajectoryMeasure T n d K
  set stepOf : ℕ → (Fin T → (Fin n × (Fin K → EuclideanSpace ℝ (Fin d)))) →
      (Fin n × (Fin K → EuclideanSpace ℝ (Fin d))) :=
    fun t ω ↦ (zossTrajIndex hn t ω, fun k ↦ zossTrajDir t k ω)
  have hstep_meas : ∀ t : ℕ, Measurable (stepOf t) :=
    fun t ↦ (measurable_zossTrajIndex hn t).prodMk (measurable_pi_iff.2 (measurable_zossTrajDir t))
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  set c₀ : Fin n × (Fin K → EuclideanSpace ℝ (Fin d)) := (⟨0, hn⟩, fun _ ↦ 0)
  have hS_out : ∀ t : ℕ, ¬(1 ≤ t ∧ t ≤ T) → stepOf t = fun _ ↦ c₀ := fun t hnot ↦
    funext fun ω ↦ Prod.ext (dite_eq_right hnot) (funext fun k ↦ dite_eq_right hnot)
  by_cases hzero : ∃ t ∈ S, ¬(1 ≤ t ∧ t ≤ T) ∧ c₀ ∉ sets t
  · obtain ⟨t₀, ht₀_S, hnot, hc₀⟩ := hzero
    have hpre_empty : stepOf t₀ ⁻¹' sets t₀ = ∅ := by ext ω; simp [hS_out t₀ hnot, hc₀]
    have hlhs0 : P (⋂ t ∈ S, stepOf t ⁻¹' sets t) = 0 := by
      have hsub : (⋂ t ∈ S, stepOf t ⁻¹' sets t) ⊆ stepOf t₀ ⁻¹' sets t₀ :=
        Set.biInter_subset_of_mem ht₀_S
      rw [hpre_empty, Set.subset_empty_iff] at hsub; rw [hsub, measure_empty]
    rw [hlhs0, Finset.prod_eq_zero ht₀_S (by rw [hpre_empty, measure_empty])]
  · have hzero' : ∀ t ∈ S, ¬(1 ≤ t ∧ t ≤ T) → c₀ ∈ sets t :=
      fun t ht hnot ↦ by_contra fun hc ↦ hzero ⟨t, ht, hnot, hc⟩
    set S₁ := S.filter fun t ↦ 1 ≤ t ∧ t ≤ T
    have hinter_S₁ : (⋂ t ∈ S, stepOf t ⁻¹' sets t) = ⋂ t ∈ S₁, stepOf t ⁻¹' sets t := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, S₁, Finset.mem_filter]
      exact ⟨fun h t ht ↦ h t ht.1, fun h t ht ↦ by
        by_cases hok : 1 ≤ t ∧ t ≤ T
        · exact h t ⟨ht, hok⟩
        · rw [hS_out t hok]; exact hzero' t ht hok⟩
    have hprod_S₁ : (∏ t ∈ S, P (stepOf t ⁻¹' sets t)) = ∏ t ∈ S₁, P (stepOf t ⁻¹' sets t) :=
      (Finset.prod_subset (Finset.filter_subset _ S) fun t ht hnot ↦ by
        have hok : ¬(1 ≤ t ∧ t ≤ T) := fun h ↦ hnot (Finset.mem_filter.2 ⟨ht, h⟩)
        rw [show stepOf t ⁻¹' sets t = Set.univ from by ext ω; simp [hS_out t hok, hzero' t ht hok],
          measure_univ]).symm
    rw [hinter_S₁, hprod_S₁]
    have hS₁_eq : ∀ t ∈ S₁, ∀ _ : 1 ≤ t, ∀ _ : t ≤ T, stepOf t = fun ω ↦ ω ⟨t - 1, by omega⟩ :=
      fun t ht _ _ ↦ funext fun ω ↦ Prod.ext (dite_eq_left (Finset.mem_filter.1 ht).2)
        (funext fun k ↦ dite_eq_left (Finset.mem_filter.1 ht).2)
    have hpi := (iIndepFun_pi (μ := fun _ : Fin T ↦ zossStepMeasure n d K) fun _ ↦ aemeasurable_id)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi
    let T_fin : Finset (Fin T) := Finset.univ.filter fun i ↦ i.1 + 1 ∈ S₁
    let sets_fin : Fin T → Set (Fin n × (Fin K → EuclideanSpace ℝ (Fin d))) :=
      fun i ↦ if i.1 + 1 ∈ S₁ then sets (i.1 + 1) else Set.univ
    have hsets_fin : ∀ i ∈ T_fin, MeasurableSet (sets_fin i) := fun i hi ↦ by
      have hi_mem := (Finset.mem_filter.1 hi).2; dsimp only [sets_fin]; rw [ite_eq_left hi_mem]
      exact hsets (i.1 + 1) (Finset.mem_filter.1 hi_mem).1
    have hinter_rew :
        (⋂ t ∈ S₁, stepOf t ⁻¹' sets t) = ⋂ i ∈ T_fin, (fun ω ↦ ω i) ⁻¹' sets_fin i := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, T_fin, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun h i hi ↦ ?_, fun h t ht ↦ ?_⟩
      · have h1 : 1 ≤ i.1 + 1 := by omega
        have ht' : i.1 + 1 ∈ S₁ := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1, h1, i.isLt⟩
        dsimp only [sets_fin]; rw [ite_eq_left hi]
        have hs := h (i.1 + 1) ht'; rwa [hS₁_eq (i.1 + 1) ht' h1 i.isLt] at hs
      · have h1 := (Finset.mem_filter.1 ht).2.1; have h2 := (Finset.mem_filter.1 ht).2.2
        have hi_mem : (⟨t - 1, by omega⟩ : Fin T).1 + 1 ∈ S₁ := by
          simpa [Nat.sub_add_cancel h1] using ht
        have hi := h ⟨t - 1, by omega⟩ hi_mem
        dsimp only [sets_fin] at hi; rw [ite_eq_left hi_mem, Nat.sub_add_cancel h1] at hi
        rwa [hS₁_eq t ht h1 h2]
    have hprod_rew : (∏ t ∈ S₁, P (stepOf t ⁻¹' sets t)) =
        ∏ i ∈ T_fin, P ((fun ω ↦ ω i) ⁻¹' sets_fin i) :=
      Finset.prod_bij (fun t ht ↦ ⟨t - 1, by
        have h1 := (Finset.mem_filter.1 ht).2.1; have h2 := (Finset.mem_filter.1 ht).2.2; omega⟩)
        (fun t ht ↦ by have h1 := (Finset.mem_filter.1 ht).2.1; simp [T_fin, h1, ht])
        (fun a ha b hb hab ↦ by
          have ha1 := (Finset.mem_filter.1 ha).2.1; have hb1 := (Finset.mem_filter.1 hb).2.1
          have hval : a - 1 = b - 1 := congrArg Fin.val hab; omega)
        (fun i hi ↦ ⟨i.1 + 1, (Finset.mem_filter.1 hi).2, by ext; simp⟩) (fun t ht ↦ by
          have h1 := (Finset.mem_filter.1 ht).2.1; have h2 := (Finset.mem_filter.1 ht).2.2
          have hi_mem : (⟨t - 1, by omega⟩ : Fin T).1 + 1 ∈ S₁ := by
            simpa [Nat.sub_add_cancel h1] using ht
          dsimp only [sets_fin]; rw [ite_eq_left hi_mem, Nat.sub_add_cancel h1, hS₁_eq t ht h1 h2])
    rw [hinter_rew, hprod_rew]; exact hpi T_fin hsets_fin

/-- Across all steps `t : ℕ`, the sampled indices `zossTrajIndex hn t` are mutually independent
under `zossTrajectoryMeasure T n d K`. -/
theorem iIndepFun_zossTrajIndex {T n d K : ℕ} (hn : 1 ≤ n) : iIndepFun
    (zossTrajIndex (T := T) (d := d) (K := K) hn) (zossTrajectoryMeasure T n d K) := by
  simpa only [Function.comp_def] using
    (iIndepFun_zossTrajStep (T := T) (d := d) (K := K) hn).comp
      (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)

end StoppingTimeAndRecurrence

end Papers.arxiv_2202_06880

end
