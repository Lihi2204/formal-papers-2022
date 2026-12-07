module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilin Abrahamsen, Lin Lin, "Efficient
   anti-symmetrization of a neural network layer by taming the sign problem", arXiv:2205.12250
   (v1), https://arxiv.org/abs/2205.12250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12250.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Nat.Choose.Basic

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Weight Concentration and First-Moment Reduction for Antisymmetrized Networks

This module establishes the probabilistic weight-concentration estimates and first-moment reduction
for Xavier/He-initialized explicitly antisymmetrized two-layer neural networks in Lean with
standard axioms.

## Main declarations

* `memLp_antisym`, `memLp_configInner_gaussEnv`, `memLp_singleNeuron_gaussEnv`,
  `memLp_two_singleNeuron_gaussEnv`, `memLp_four_singleNeuron_gaussEnv`: $L^p$ membership helpers
  for antisymmetrized functions and polynomially bounded activations under Gaussian envelopes.
* `condExp_antisym_twoLayerNN`, `exp_antisym_twoLayerNN`: conditional and unconditional
  first-moment reductions over output and first-layer weights.
* `measureReal_configNormSq_lt_half_ctilde`, `measureReal_configNormSq_gt_two_ctilde`,
  `measureReal_configSupNorm_gt`, `measureReal_not_isTypicalSingleWeight_le`,
  `tendsto_measureReal_not_isTypicalSingleWeight`: chi-squared and Gaussian entrywise tail bounds
  for single-neuron weight vectors.
* `measureReal_weightSep_lt`, `tendsto_measureReal_not_isTypicalSep_concreteDelta`: pairwise
  weight-separation lower-tail estimate and asymptotic typical separation.
* `condExp_antisym_twoLayerNN_le_of_forall`, `le_condExp_antisym_twoLayerNN_of_forall`,
  `condExp_antisym_twoLayerNN_typical_bounds`, `tendsto_measureReal_isTypicalWeightMat_of_lt`,
  `exists_const_tendsto_measureReal_isTypicalWeightMat`, `tendsto_measureReal_half_typical_and_sep`:
  two-sided typicality bounds and high-probability typicality theorems.
* `exists_isTypicalSingleWeight`, `exists_isTypicalSingleWeight_and_sep_four_one`,
  `exists_isTypicalWeightMat`, `eventually_exists_isTypicalWeightMat`: non-vacuity witnesses.

## Source correspondence

* First-moment reduction (`condExp_antisym_twoLayerNN`, `exp_antisym_twoLayerNN`): reduction lemma
  in Section 4 of `arXiv:2205.12250v2`.
* Norm concentration, separation tail bound (`measureReal_weightSep_lt`), and high-probability
  two-sided typicality bounds (`condExp_antisym_twoLayerNN_typical_bounds`,
  `exists_const_tendsto_measureReal_isTypicalWeightMat`): Section 4 and Appendix A of
  `arXiv:2205.12250v2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_12250

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Topology NNReal ENNReal BigOperators

/-! ### Continuity, Measurability, and `L^p` Helpers -/

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  rw [show (fun x ↦ s.sup' hs (fun i ↦ f i x)) = s.sup' hs f from
    funext fun x ↦ (Finset.sup'_apply hs f x).symm]
  exact Finset.sup'_induction hs f (fun _ h₁ _ h₂ ↦ h₁.max h₂) hf

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  rw [show (fun x ↦ s.inf' hs (fun i ↦ f i x)) = s.inf' hs f from
    funext fun x ↦ (Finset.inf'_apply hs f x).symm]
  exact Finset.inf'_induction hs f (fun _ h₁ _ h₂ ↦ h₁.min h₂) hf

/-- Antisymmetrization preserves `L^p` membership under any product measure `prodMeasure ρ`. -/
theorem memLp_antisym {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ρ]
    {f : Config n d → ℂ} {p : ℝ≥0∞} (hf : MemLp f p (prodMeasure ρ)) :
    MemLp (antisym f) p (prodMeasure ρ) := by
  rw [show antisym f = fun x ↦ ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) *
      ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π f x from by
    ext x; rw [antisym_def]]
  exact (memLp_finsetSum Finset.univ fun π _ ↦
    (hf.comp_measurePreserving (measurePreserving_permAct_prodMeasure ρ π)).const_mul _).const_mul _

/-- The squared Hilbert–Schmidt norm `configNormSq` is continuous on `Config n d`. -/
theorem continuous_configNormSq (n d : ℕ) : Continuous (configNormSq (n := n) (d := d)) := by
  rw [show configNormSq (n := n) (d := d) = ∑ i : Fin n, fun w ↦ ‖w i‖ ^ 2 from by
    ext w; simp [configNormSq_def]]
  exact Finset.sum_induction (fun i : Fin n ↦ fun w : Config n d ↦ ‖w i‖ ^ 2)
    (fun g ↦ Continuous g) (fun _ _ h₁ h₂ ↦ h₁.add h₂) continuous_const
    fun i _ ↦ (continuous_apply i).norm.pow 2

/-- The squared Hilbert–Schmidt norm `configNormSq` is measurable on `Config n d`. -/
theorem measurable_configNormSq (n d : ℕ) : Measurable (configNormSq (n := n) (d := d)) :=
  (continuous_configNormSq n d).measurable

/-- The entrywise supremum norm `configSupNorm` is continuous on `Config n d`. -/
theorem continuous_configSupNorm (n d : ℕ) : Continuous (configSupNorm (n := n) (d := d)) := by
  rw [show configSupNorm (n := n) (d := d) = fun w ↦
      if h : 0 < n ∧ 0 < d then
        Finset.univ.sup' ⟨(⟨0, h.1⟩, ⟨0, h.2⟩), Finset.mem_univ _⟩
          (fun p : Fin n × Fin d ↦ |(w p.1).ofLp p.2|)
      else 0 from by ext w; rw [configSupNorm_def]]
  split_ifs with h
  · exact continuous_finset_sup' _ (fun p : Fin n × Fin d ↦ fun w : Config n d ↦
      |(w p.1).ofLp p.2|) fun p _ ↦
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) p.2).comp (continuous_apply p.1)).abs
  · exact continuous_const

/-- The entrywise supremum norm `configSupNorm` is measurable on `Config n d`. -/
theorem measurable_configSupNorm (n d : ℕ) : Measurable (configSupNorm (n := n) (d := d)) :=
  (continuous_configSupNorm n d).measurable

/-- The pairwise separation `weightSep` is continuous on `Config n d`. -/
theorem continuous_weightSep (n d : ℕ) : Continuous (weightSep (n := n) (d := d)) := by
  rw [show weightSep (n := n) (d := d) = fun w ↦
      if h : 2 ≤ n then
        (1 / 2 : ℝ) *
          ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).inf'
            ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
            (fun p ↦ min ‖w p.1 - w p.2‖ ‖w p.1 + w p.2‖)
      else 0 from by ext w; rw [weightSep_def]]
  split_ifs with h
  · exact continuous_const.mul (continuous_finset_inf' _
      (fun p : Fin n × Fin n ↦ fun w : Config n d ↦ min ‖w p.1 - w p.2‖ ‖w p.1 + w p.2‖)
      fun p _ ↦ ((continuous_apply p.1).sub (continuous_apply p.2)).norm.min
        ((continuous_apply p.1).add (continuous_apply p.2)).norm)
  · exact continuous_const

/-- The pairwise separation `weightSep` is measurable on `Config n d`. -/
theorem measurable_weightSep (n d : ℕ) : Measurable (weightSep (n := n) (d := d)) :=
  (continuous_weightSep n d).measurable

/-- The set of single-neuron weight vectors satisfying `IsTypicalSingleWeight` is measurable. -/
theorem measurableSet_isTypicalSingleWeight (n d : ℕ) (C ctilde : ℝ) :
    MeasurableSet {w : Config n d | IsTypicalSingleWeight C ctilde w} := by
  simp_rw [isTypicalSingleWeight_def, Set.ofPred_and]
  exact (measurableSet_le measurable_const (measurable_configNormSq n d)).inter
    ((measurableSet_le (measurable_configNormSq n d) measurable_const).inter
      (measurableSet_le (measurable_configSupNorm n d) measurable_const))

/-- The set of single-neuron weight vectors satisfying `IsTypicalSep` is measurable. -/
theorem measurableSet_isTypicalSep (n d : ℕ) (δ : ℕ → ℝ) :
    MeasurableSet {w : Config n d | IsTypicalSep δ w} := by
  simp_rw [isTypicalSep_def]
  exact measurableSet_le measurable_const (measurable_weightSep n d)

private lemma measurable_filter_card_mem {m : ℕ} {α : Type*} [MeasurableSpace α]
    {A : Set α} (hA : MeasurableSet A) [DecidablePred (· ∈ A)] :
    Measurable (fun W : Fin m → α ↦ (Finset.univ.filter (fun k : Fin m ↦ W k ∈ A)).card) := by
  have heq : (fun W : Fin m → α ↦ (Finset.univ.filter (fun k : Fin m ↦ W k ∈ A)).card) =
      fun W ↦ ∑ k : Fin m, A.indicator (fun _ ↦ (1 : ℕ)) (W k) := by
    ext W; rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : W k ∈ A <;> simp [hk]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (measurable_const.indicator hA).comp (measurable_pi_apply k)

/-- The set of weight matrices satisfying `IsTypicalWeightMat` is measurable. -/
theorem measurableSet_isTypicalWeightMat (m n d : ℕ) (C ctilde : ℝ) (δ : ℕ → ℝ) :
    MeasurableSet {W : Fin m → Config n d | IsTypicalWeightMat C ctilde δ W} := by
  classical
  simp_rw [isTypicalWeightMat_iff_card_filter, Set.ofPred_and]
  have h1 : MeasurableSet
      {W : Fin m → Config n d | ∀ k : Fin m, IsTypicalSingleWeight C ctilde (W k)} := by
    rw [show {W : Fin m → Config n d | ∀ k : Fin m, IsTypicalSingleWeight C ctilde (W k)} =
        ⋂ k : Fin m, (fun W : Fin m → Config n d ↦ W k) ⁻¹'
          {w | IsTypicalSingleWeight C ctilde w} by ext; simp]
    exact MeasurableSet.iInter fun k ↦
      (measurableSet_isTypicalSingleWeight n d C ctilde).preimage (measurable_pi_apply k)
  exact h1.inter (measurableSet_le measurable_const
    (measurable_const.mul (measurable_filter_card_mem (measurableSet_isTypicalSep n d δ))))

/-- Affine functions `x ↦ configInner w x + b` lie in `L^p(prodMeasure (gaussEnv d))` for all
finite `p`. -/
theorem memLp_configInner_gaussEnv {n d : ℕ} (w : Config n d) (b : ℝ)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun x : Config n d ↦ configInner w x + b) p (prodMeasure (gaussEnv d)) := by
  rw [show (fun x : Config n d ↦ configInner w x + b) =
      (fun x ↦ ∑ i : Fin n, ⟪w i, x i⟫_ℝ) + fun _ ↦ b from by ext x; simp [configInner_def]]
  have hterm : ∀ i : Fin n,
      MemLp (fun x : Config n d ↦ ⟪w i, x i⟫_ℝ) p (prodMeasure (gaussEnv d)) := fun i ↦ by
    have hdual : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w i, y⟫_ℝ) p (gaussEnv d) := by
      rw [gaussEnv_def]
      exact IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d))) (innerSL ℝ (w i)) p hp
    rw [prodMeasure_def]; exact hdual.comp_measurePreserving (measurePreserving_eval _ i)
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hterm i).add (memLp_const b)

/-- A single neuron with measurable, polynomially bounded activation lies in
`L^p(prodMeasure (gaussEnv d))` for all finite `p`. -/
theorem memLp_singleNeuron_gaussEnv {n d : ℕ} {τ : ℝ → ℂ} (hτ : Measurable τ)
    {A B q : ℝ} (hq : 0 ≤ q) (hbound : ∀ y : ℝ, ‖τ y‖ ≤ A + B * |y| ^ q)
    (w : Config n d) (b : ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (singleNeuron τ w b) p (prodMeasure (gaussEnv d)) := by
  have hmeas : AEStronglyMeasurable (singleNeuron τ w b) (prodMeasure (gaussEnv d)) := by
    rw [show singleNeuron τ w b = fun x ↦ τ (configInner w x + b) by ext x; rw [singleNeuron_def]]
    exact (hτ.comp ((measurable_configInner_right w).add_const b)).aestronglyMeasurable
  rcases hq.eq_or_lt with rfl | hq_pos
  · refine MemLp.of_le (memLp_const (A + B)) hmeas (ae_of_all _ fun x ↦ ?_)
    simpa [singleNeuron_apply] using (hbound (configInner w x + b)).trans (le_abs_self _)
  · by_cases hp0 : p = 0
    · subst hp0; exact memLp_zero_iff_aestronglyMeasurable.mpr hmeas
    · set q' : ℝ≥0∞ := ENNReal.ofReal q
      have hrpow : MemLp (fun x : Config n d ↦ |configInner w x + b| ^ q) p
          (prodMeasure (gaussEnv d)) := by
        have h := (memLp_configInner_gaussEnv w b
          (ENNReal.mul_ne_top hp (ENNReal.ofReal_ne_top (r := q)))).norm_rpow_div q'
        rw [ENNReal.mul_div_cancel_right (ENNReal.ofReal_ne_zero_iff.mpr hq_pos)
          ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq] at h
        simpa only [Real.norm_eq_abs] using h
      refine MemLp.of_le ((memLp_const A).add (hrpow.const_mul B)) hmeas (ae_of_all _ fun x ↦ ?_)
      rw [singleNeuron_apply, Real.norm_eq_abs]
      exact (hbound (configInner w x + b)).trans (le_abs_self _)

/-- Specialization of `memLp_singleNeuron_gaussEnv` to `p = 2`. -/
theorem memLp_two_singleNeuron_gaussEnv {n d : ℕ} {τ : ℝ → ℂ} (hτ : Measurable τ)
    {A B q : ℝ} (hq : 0 ≤ q) (hbound : ∀ y : ℝ, ‖τ y‖ ≤ A + B * |y| ^ q)
    (w : Config n d) (b : ℝ) :
    MemLp (singleNeuron τ w b) 2 (prodMeasure (gaussEnv d)) :=
  memLp_singleNeuron_gaussEnv hτ hq hbound w b ENNReal.ofNat_ne_top

/-- Specialization of `memLp_singleNeuron_gaussEnv` to `p = 4`. -/
theorem memLp_four_singleNeuron_gaussEnv {n d : ℕ} {τ : ℝ → ℂ} (hτ : Measurable τ)
    {A B q : ℝ} (hq : 0 ≤ q) (hbound : ∀ y : ℝ, ‖τ y‖ ≤ A + B * |y| ^ q)
    (w : Config n d) (b : ℝ) :
    MemLp (singleNeuron τ w b) 4 (prodMeasure (gaussEnv d)) :=
  memLp_singleNeuron_gaussEnv hτ hq hbound w b ENNReal.ofNat_ne_top

/-! ### First-Moment Reduction (`lem:singleneuron_E`) -/

private lemma mul_eq_prod_coord_ite {m : ℕ} (k l : Fin m) (a : Fin m → ℝ) :
    a k * a l = ∏ i : Fin m, if i = k then (if i = l then a i ^ 2 else a i)
      else if i = l then a i else 1 := by
  by_cases hkl : k = l
  · subst hkl
    rw [show (fun i : Fin m ↦ if i = k then (if i = k then a i ^ 2 else a i)
        else if i = k then a i else 1) = fun i ↦ if i = k then a i ^ 2 else 1 from
      funext fun i ↦ by split_ifs <;> rfl,
      Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ k), sq]
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), ite_eq_left rfl,
      ite_eq_right hkl, ← Finset.mul_prod_erase (Finset.univ.erase k) _
        (Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩),
      ite_eq_right (Ne.symm hkl), ite_eq_left rfl, Finset.prod_eq_one fun i hi ↦ by
        rw [ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
          ite_eq_right (Finset.mem_erase.mp hi).1], mul_one]

private lemma integrable_and_integral_xavierHeAMeasure_mul {m : ℕ} {ctilde : ℝ} (hct : 0 ≤ ctilde)
    (k l : Fin m) :
    Integrable (fun a : Fin m → ℝ ↦ a k * a l) (xavierHeAMeasure m ctilde) ∧
      ∫ a : Fin m → ℝ, a k * a l ∂(xavierHeAMeasure m ctilde) =
        if k = l then ctilde / (m : ℝ) else 0 := by
  rw [xavierHeAMeasure_eq_of_nonneg hct]
  set v : ℝ≥0 := ⟨ctilde / (m : ℝ), by positivity⟩
  set μ₀ : Measure ℝ := gaussianReal 0 v
  let f : Fin m → ℝ → ℝ := fun i x ↦
    if i = k then (if i = l then x ^ 2 else x) else if i = l then x else 1
  have hprod : (fun a : Fin m → ℝ ↦ a k * a l) = fun a ↦ ∏ i : Fin m, f i (a i) :=
    funext (mul_eq_prod_coord_ite k l)
  have hid : Integrable (fun x : ℝ ↦ x) μ₀ :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ₀ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal' 2 (by simp) (μ := 0) (v := v)).integrable_norm_rpow
        (by simp) (by simp)
  refine ⟨hprod ▸ Integrable.fintype_prod_dep (fun i ↦ by
    dsimp [f]; split_ifs <;> [exact hsq; exact hid; exact hid; exact integrable_const 1]), ?_⟩
  rw [hprod, integral_fintype_prod_eq_prod f]
  simp_rw [fun i : Fin m ↦ show ∫ x, f i x ∂μ₀ =
      if i = k then (if i = l then (v : ℝ) else 0) else if i = l then 0 else 1 by
    dsimp [f]; split_ifs
    · rw [TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero]
    all_goals simp [μ₀]]
  by_cases hkl : k = l
  · subst hkl
    rw [show (fun i : Fin m ↦ if i = k then (if i = k then (v : ℝ) else 0)
        else if i = k then 0 else 1) = fun i ↦ if i = k then (v : ℝ) else 1 from
      funext fun i ↦ by split_ifs <;> rfl,
      ite_eq_left rfl, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ k)]; rfl
  · rw [ite_eq_right hkl]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [ite_eq_left rfl, ite_eq_right hkl])

/-- Conditional expectation of the squared `L^2(ρ_n)` norm of an antisymmetrized two-layer network
over the outer-layer weights `a ~ N(0, (ctilde / m) I)`. -/
theorem condExp_antisym_twoLayerNN {m n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {τ : ℝ → ℂ} (W : Fin m → Config n d) (b : Fin m → ℝ)
    (hmem : ∀ k : Fin m, MemLp (singleNeuron τ (W k) (b k)) 2 (prodMeasure ρ))
    {ctilde : ℝ} (hct : 0 ≤ ctilde) :
    ∫ a : Fin m → ℝ, rhoNormSq ρ (antisym (twoLayerNN τ W a b)) ∂(xavierHeAMeasure m ctilde) =
      (ctilde / (m : ℝ)) * ∑ k : Fin m, rhoNormSq ρ (antisym (singleNeuron τ (W k) (b k))) := by
  let g : Fin m → Config n d → ℂ := fun k ↦ antisym (singleNeuron τ (W k) (b k))
  have hint_inner : ∀ k l : Fin m,
      Integrable (fun x ↦ starRingEnd ℂ (g k x) * g l x) (prodMeasure ρ) := fun k l ↦
    (memLp_antisym ρ (hmem k)).star.integrable_mul (memLp_antisym ρ (hmem l))
  have hexpand : ∀ a : Fin m → ℝ, rhoNormSq ρ (antisym (twoLayerNN τ W a b)) =
      ∑ k : Fin m, ∑ l : Fin m, (a k * a l) * (rhoInner ρ (g k) (g l)).re := fun a ↦ by
    have hinner : rhoInner ρ (antisym (twoLayerNN τ W a b)) (antisym (twoLayerNN τ W a b)) =
        ∑ k : Fin m, ∑ l : Fin m, ((a k * a l : ℝ) : ℂ) * rhoInner ρ (g k) (g l) := by
      rw [rhoInner_def, show (fun x : Config n d ↦
            starRingEnd ℂ (antisym (twoLayerNN τ W a b) x) * antisym (twoLayerNN τ W a b) x) =
          fun x ↦ ∑ k : Fin m, ∑ l : Fin m,
            ((a k * a l : ℝ) : ℂ) * (starRingEnd ℂ (g k x) * g l x) from by
        ext x; simp only [antisym_twoLayerNN]
        change starRingEnd ℂ (∑ k : Fin m, (a k : ℂ) * g k x) *
            (∑ l : Fin m, (a l : ℂ) * g l x) = _
        simp only [map_sum, map_mul, Complex.conj_ofReal]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by push_cast; ring]
      rw [integral_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦ (hint_inner k l).const_mul _]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_finsetSum _ fun l _ ↦ (hint_inner k l).const_mul _]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, rhoInner_def]
    have hre := congrArg Complex.re hinner
    rw [rhoInner_self_eq_ofReal_rhoNormSq, Complex.ofReal_re] at hre
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hre
  have hint_prod : ∀ k l : Fin m,
      Integrable (fun a : Fin m → ℝ ↦ (a k * a l) * (rhoInner ρ (g k) (g l)).re)
        (xavierHeAMeasure m ctilde) := fun k l ↦
    (integrable_and_integral_xavierHeAMeasure_mul hct k l).1.mul_const _
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_prod k l]
  calc
    ∑ k : Fin m, ∫ a : Fin m → ℝ,
        ∑ l : Fin m, (a k * a l) * (rhoInner ρ (g k) (g l)).re ∂(xavierHeAMeasure m ctilde)
      = ∑ k : Fin m, (ctilde / (m : ℝ)) * (rhoInner ρ (g k) (g k)).re := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_finsetSum _ fun l _ ↦ hint_prod k l]
          simp_rw [integral_mul_const, (integrable_and_integral_xavierHeAMeasure_mul hct k _).2,
            ite_mul, zero_mul, Finset.sum_ite_eq Finset.univ k (fun _ ↦ (ctilde / (m : ℝ)) * _),
            ite_eq_left (Finset.mem_univ k)]
    _ = (ctilde / (m : ℝ)) * ∑ k : Fin m, rhoNormSq ρ (g k) := by
          rw [← Finset.mul_sum]
          exact congrArg ((ctilde / (m : ℝ)) * ·) (Finset.sum_congr rfl fun k _ ↦ by
            rw [rhoInner_self_eq_ofReal_rhoNormSq, Complex.ofReal_re])

/-- Unconditional first-moment reduction for an antisymmetrized two-layer network with constant
bias `b₀` over Xavier/He weights `(W, a)`. -/
theorem exp_antisym_twoLayerNN {m n d : ℕ} (hm : 0 < m)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {τ : ℝ → ℂ} (b₀ : ℝ)
    (hmem : ∀ w : Config n d, MemLp (singleNeuron τ w b₀) 2 (prodMeasure ρ))
    {ctilde : ℝ} (hct : 0 ≤ ctilde)
    (hint : Integrable (fun w : Config n d ↦ rhoNormSq ρ (antisym (singleNeuron τ w b₀)))
      (xavierHeSingleWMeasure n d ctilde)) :
    ∫ W : Fin m → Config n d,
      (∫ a : Fin m → ℝ,
        rhoNormSq ρ (antisym (twoLayerNN τ W a (fun _ ↦ b₀))) ∂(xavierHeAMeasure m ctilde))
      ∂(xavierHeWMeasure m n d ctilde) =
      ctilde * ∫ w : Config n d,
        rhoNormSq ρ (antisym (singleNeuron τ w b₀)) ∂(xavierHeSingleWMeasure n d ctilde) := by
  have hcond : (fun W : Fin m → Config n d ↦
      ∫ a : Fin m → ℝ, rhoNormSq ρ (antisym (twoLayerNN τ W a (fun _ ↦ b₀)))
        ∂(xavierHeAMeasure m ctilde)) =
      fun W ↦ (ctilde / (m : ℝ)) *
        ∑ k : Fin m, rhoNormSq ρ (antisym (singleNeuron τ (W k) b₀)) := by
    ext W; exact condExp_antisym_twoLayerNN ρ W (fun _ ↦ b₀) (fun k ↦ hmem (W k)) hct
  rw [hcond, integral_const_mul, xavierHeWMeasure_def,
    integral_finsetSum _ fun k _ ↦
      integrable_comp_eval (μ := fun _ : Fin m ↦ xavierHeSingleWMeasure n d ctilde) hint]
  simp_rw [integral_comp_eval (μ := fun _ : Fin m ↦ xavierHeSingleWMeasure n d ctilde)
    hint.aestronglyMeasurable, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hm_ne]

/-! ### Norm Concentration of `xavierHeSingleWMeasure` -/

private def flatConfigEquiv (n d : ℕ) :
    (Fin n × Fin d → ℝ) ≃ᵐ Config n d where
  toFun x i := WithLp.toLp 2 (fun j ↦ x (i, j))
  invFun w p := (w p.1).ofLp p.2
  left_inv x := by ext ⟨i, j⟩; rfl
  right_inv w := by ext i j; rfl
  measurable_toFun := measurable_pi_iff.mpr fun i ↦
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j))
  measurable_invFun := measurable_pi_iff.mpr fun p ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) p.2).measurable.comp (measurable_pi_apply p.1)

private lemma measurePreserving_flatConfigEquiv (n d : ℕ) (v : ℝ≥0) :
    MeasurePreserving (flatConfigEquiv n d)
      (Measure.pi fun _ : Fin n × Fin d ↦ gaussianReal 0 v)
      (Measure.pi fun _ : Fin n ↦
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v).map (WithLp.toLp 2)) := by
  let μ₀ := gaussianReal 0 v
  let e := Equiv.sigmaEquivProd (Fin n) (Fin d)
  let eA := (MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin d ↦ ℝ) e).symm
  have hmpA : MeasurePreserving eA (Measure.pi fun _ : Fin n × Fin d ↦ μ₀)
      (Measure.pi fun _ : (i : Fin n) × Fin d ↦ μ₀) :=
    MeasurePreserving.symm (MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin d ↦ ℝ) e)
      (measurePreserving_piCongrLeft (fun _ ↦ μ₀) e)
  have hmp₁ := (TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin d) ↦ μ₀)).comp hmpA
  have hmp₂ : MeasurePreserving (fun (y : Fin n → Fin d → ℝ) i ↦ WithLp.toLp 2 (y i))
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μ₀)
      (Measure.pi fun _ : Fin n ↦ (Measure.pi fun _ : Fin d ↦ μ₀).map (WithLp.toLp 2)) :=
    measurePreserving_pi _ _ fun _ ↦ (WithLp.measurable_toLp 2 _).measurePreserving _
  have hcomp : (fun (y : Fin n → Fin d → ℝ) i ↦ WithLp.toLp 2 (y i)) ∘
      (MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin d) ↦ ℝ) ∘ eA) = flatConfigEquiv n d := by
    ext x i j; rfl
  rw [← hcomp]; exact hmp₂.comp hmp₁

private lemma xavierHeSingleWMeasure_eq_map_flat {n d : ℕ} {ctilde : ℝ} (hct : 0 ≤ ctilde) :
    xavierHeSingleWMeasure n d ctilde =
      (Measure.pi fun _ : Fin n × Fin d ↦
        gaussianReal 0 ⟨ctilde / (n * d : ℝ), by positivity⟩).map (flatConfigEquiv n d) := by
  rw [xavierHeSingleWMeasure_eq_of_nonneg hct]
  exact (measurePreserving_flatConfigEquiv n d _).map_eq.symm

private lemma map_configNormSq_xavierHeSingleWMeasure {n d : ℕ} {ctilde : ℝ} (hct : 0 ≤ ctilde) :
    (xavierHeSingleWMeasure n d ctilde).map configNormSq =
      (TauCeti.Probability.chiSquaredMeasure (n * d : ℕ)).map ((ctilde / (n * d : ℝ)) * ·) := by
  set v : ℝ≥0 := ⟨ctilde / (n * d : ℝ), by positivity⟩
  rw [xavierHeSingleWMeasure_eq_map_flat hct,
    Measure.map_map (measurable_configNormSq n d) (flatConfigEquiv n d).measurable]
  have hcomp : configNormSq ∘ (flatConfigEquiv n d) =
      fun x : Fin n × Fin d → ℝ ↦ ∑ p, x p ^ 2 := by
    ext x; rw [Function.comp_apply, configNormSq_def]
    simp_rw [fun i ↦ show ‖flatConfigEquiv n d x i‖ ^ 2 = ∑ j : Fin d, x (i, j) ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl]
    exact (Fintype.sum_prod_type (fun p : Fin n × Fin d ↦ x p ^ 2)).symm
  rw [hcomp, TauCeti.Probability.map_sum_sq_pi_gaussianReal v, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]; rfl

private lemma integrable_exp_chiSquared {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun z : ℝ ↦ Real.exp (t * z)) (TauCeti.Probability.chiSquaredMeasure k) := by
  have hmem : t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure k) := by
    rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk]; exact ht
  simpa [integrableExpSet] using hmem

private lemma measureReal_configNormSq_le_chiSquared (n d : ℕ) {ctilde : ℝ} (hct : 0 ≤ ctilde)
    (A S T : Set ℝ) (hS : MeasurableSet S) (hAS : ∀ z ∈ A, z ∈ S)
    (hST : (fun z : ℝ ↦ ctilde / (n * d : ℝ) * z) ⁻¹' S = T) :
    (xavierHeSingleWMeasure n d ctilde).real {w | configNormSq w ∈ A} ≤
      (TauCeti.Probability.chiSquaredMeasure (n * d : ℕ)).real T := by
  calc
    (xavierHeSingleWMeasure n d ctilde).real {w | configNormSq w ∈ A}
      ≤ ((xavierHeSingleWMeasure n d ctilde).map configNormSq).real S := by
          rw [measureReal_def, measureReal_def, Measure.map_apply (measurable_configNormSq n d) hS]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ hw ↦ hAS _ hw)
    _ = (TauCeti.Probability.chiSquaredMeasure (n * d : ℕ)).real T := by
          rw [map_configNormSq_xavierHeSingleWMeasure hct, measureReal_def, measureReal_def,
            Measure.map_apply (measurable_const_mul _) hS, hST]

/-- Lower chi-squared tail bound: `P(‖w‖_F^2 < ctilde / 2) ≤ (√e / 2)^{nd / 2}`. -/
theorem measureReal_configNormSq_lt_half_ctilde (n d : ℕ) {ctilde : ℝ} (hct : 0 < ctilde) :
    (xavierHeSingleWMeasure n d ctilde).real {w | configNormSq w < ctilde / 2} ≤
      (Real.sqrt (Real.exp 1) / 2) ^ ((n * d : ℝ) / 2) := by
  by_cases hnd : n * d = 0
  · rw [show (n * d : ℝ) = 0 by exact_mod_cast hnd, zero_div, Real.rpow_zero]
    exact measureReal_le_one
  have hnd_pos : (0 : ℝ) < (n * d : ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnd)
  have hnd_r : (0 : ℝ) < n * d := by exact_mod_cast hnd_pos
  have hpre : (fun z : ℝ ↦ ctilde / (n * d : ℝ) * z) ⁻¹' Set.Iic (ctilde / 2) =
      Set.Iic ((n * d : ℝ) / 2) := by
    ext z; simp only [Set.mem_preimage, Set.mem_Iic, div_mul_eq_mul_div, div_le_iff₀ hnd_r]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (n * d : ℕ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hnd_pos.le
  have hchernoff := measure_le_le_exp_mul_mgf (X := id)
    (μ := TauCeti.Probability.chiSquaredMeasure (n * d : ℕ)) ((n * d : ℝ) / 2) (t := -1 / 2)
    (by norm_num) (integrable_exp_chiSquared hnd_pos (by norm_num))
  have hmgf : mgf id (TauCeti.Probability.chiSquaredMeasure (n * d : ℕ)) (-1 / 2) =
      (2 : ℝ)⁻¹ ^ ((n * d : ℝ) / 2) := by
    rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hnd_pos.le (by norm_num),
      show (1 : ℝ) - 2 * (-1 / 2 : ℝ) = 2 by norm_num,
      Real.rpow_neg zero_le_two, Real.inv_rpow zero_le_two]; norm_cast
  have hexp_eq : Real.exp (-(-1 / 2 : ℝ) * ((n * d : ℝ) / 2)) =
      (Real.sqrt (Real.exp 1)) ^ ((n * d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Real.exp_pos 1).le, Real.exp_one_rpow]; congr 1; ring
  calc
    (xavierHeSingleWMeasure n d ctilde).real {w | configNormSq w < ctilde / 2}
      ≤ (TauCeti.Probability.chiSquaredMeasure (n * d : ℕ)).real (Set.Iic ((n * d : ℝ) / 2)) :=
          measureReal_configNormSq_le_chiSquared n d hct.le
            (Set.Iio (ctilde / 2)) (Set.Iic (ctilde / 2)) (Set.Iic ((n * d : ℝ) / 2))
            measurableSet_Iic (fun _ ↦ le_of_lt) hpre
    _ ≤ Real.exp (-(-1 / 2 : ℝ) * ((n * d : ℝ) / 2)) *
          mgf id (TauCeti.Probability.chiSquaredMeasure (n * d : ℕ)) (-1 / 2) := hchernoff
    _ = (Real.sqrt (Real.exp 1) / 2) ^ ((n * d : ℝ) / 2) := by
          rw [hmgf, hexp_eq, ← Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), ← div_eq_mul_inv]

/-- Upper chi-squared tail bound: `P(2 ctilde < ‖w‖_F^2) ≤ (2 / e)^{nd / 2}`. -/
theorem measureReal_configNormSq_gt_two_ctilde (n d : ℕ) {ctilde : ℝ} (hct : 0 < ctilde) :
    (xavierHeSingleWMeasure n d ctilde).real {w | 2 * ctilde < configNormSq w} ≤
      (2 / Real.exp 1) ^ ((n * d : ℝ) / 2) := by
  by_cases hnd : n * d = 0
  · rw [show (n * d : ℝ) = 0 by exact_mod_cast hnd, zero_div, Real.rpow_zero]
    exact measureReal_le_one
  have hnd_pos : (0 : ℝ) < (n * d : ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnd)
  have hnd_r : (0 : ℝ) < n * d := by exact_mod_cast hnd_pos
  have hpre : (fun z : ℝ ↦ ctilde / (n * d : ℝ) * z) ⁻¹' Set.Ici (2 * ctilde) =
      Set.Ici (2 * (n * d : ℝ)) := by
    ext z; simp only [Set.mem_preimage, Set.mem_Ici, div_mul_eq_mul_div, le_div_iff₀ hnd_r]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (n * d : ℕ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hnd_pos.le
  have hchernoff := measure_ge_le_exp_mul_mgf (X := id)
    (μ := TauCeti.Probability.chiSquaredMeasure (n * d : ℕ)) (2 * (n * d : ℝ)) (t := 1 / 4)
    (by norm_num) (integrable_exp_chiSquared hnd_pos (by norm_num))
  have hmgf : mgf id (TauCeti.Probability.chiSquaredMeasure (n * d : ℕ)) (1 / 4) =
      (2 : ℝ) ^ ((n * d : ℝ) / 2) := by
    rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hnd_pos.le (by norm_num),
      show (1 : ℝ) - 2 * (1 / 4 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]; norm_cast
  have hexp_eq : Real.exp (-(1 / 4 : ℝ) * (2 * (n * d : ℝ))) =
      (Real.exp 1)⁻¹ ^ ((n * d : ℝ) / 2) := by
    rw [← Real.rpow_neg_one (Real.exp 1), ← Real.rpow_mul (Real.exp_pos 1).le, Real.exp_one_rpow]
    congr 1; ring
  calc
    (xavierHeSingleWMeasure n d ctilde).real {w | 2 * ctilde < configNormSq w}
      ≤ (TauCeti.Probability.chiSquaredMeasure (n * d : ℕ)).real (Set.Ici (2 * (n * d : ℝ))) :=
          measureReal_configNormSq_le_chiSquared n d hct.le
            (Set.Ioi (2 * ctilde)) (Set.Ici (2 * ctilde)) (Set.Ici (2 * (n * d : ℝ)))
            measurableSet_Ici (fun _ ↦ le_of_lt) hpre
    _ ≤ Real.exp (-(1 / 4 : ℝ) * (2 * (n * d : ℝ))) *
          mgf id (TauCeti.Probability.chiSquaredMeasure (n * d : ℕ)) (1 / 4) := hchernoff
    _ = (2 / Real.exp 1) ^ ((n * d : ℝ) / 2) := by
          rw [hmgf, hexp_eq, ← Real.mul_rpow (by positivity) zero_le_two, mul_comm,
            ← div_eq_mul_inv]

private lemma measureReal_abs_gaussianReal_gt {v : ℝ≥0} (hv : 0 < (v : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {y : ℝ | t < |y|} ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  set σ : ℝ := Real.sqrt (v : ℝ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (σ * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    exact congrArg (gaussianReal 0) (NNReal.coe_injective (Real.sq_sqrt hv.le).symm)
  have hpre : (σ * ·) ⁻¹' {y : ℝ | t < |y|} = Set.Ioi (t / σ) ∪ {y : ℝ | t / σ < -y} := by
    ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi]
    rw [abs_mul, abs_of_pos hσ_pos, mul_comm σ |y|, ← div_lt_iff₀ hσ_pos, lt_abs]
  have hsym : (gaussianReal 0 1).real {y : ℝ | t / σ < -y} =
      (gaussianReal 0 1).real (Set.Ioi (t / σ)) := by
    conv_rhs => rw [← show (gaussianReal 0 1).map (fun y : ℝ ↦ -y) = gaussianReal 0 1 by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)]
    rw [measureReal_def, measureReal_def, Measure.map_apply measurable_neg measurableSet_Ioi]; rfl
  rw [hmap, measureReal_def, Measure.map_apply (measurable_const_mul σ)
    (measurableSet_lt measurable_const continuous_abs.measurable), hpre, ← measureReal_def]
  calc (gaussianReal 0 1).real (Set.Ioi (t / σ) ∪ {y : ℝ | t / σ < -y})
      ≤ (gaussianReal 0 1).real (Set.Ioi (t / σ)) +
          (gaussianReal 0 1).real {y : ℝ | t / σ < -y} := measureReal_union_le _ _
    _ = 2 * gaussianQ (t / σ) := by rw [hsym, ← gaussianQ_eq_measureReal_Ioi, two_mul]
    _ ≤ 2 * ((1 / 2) * Real.exp (-(t / σ) ^ 2 / 2)) := by
          gcongr; exact gaussianQ_le_half_mul_exp_neg_sq_div_two (div_nonneg ht hσ_pos.le)
    _ = Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by rw [div_pow, Real.sq_sqrt hv.le]; ring_nf

/-- Union-bound Gaussian entrywise tail estimate for `configSupNorm`. -/
theorem measureReal_configSupNorm_gt {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {ctilde : ℝ} (hct : 0 < ctilde) {t : ℝ} (ht : 0 ≤ t) :
    (xavierHeSingleWMeasure n d ctilde).real {w | t < configSupNorm w} ≤
      2 * (n * d : ℝ) * Real.exp (-(n * d : ℝ) * t ^ 2 / (2 * ctilde)) := by
  set v : ℝ≥0 := ⟨ctilde / (n * d : ℝ), by positivity⟩
  have hv_pos : 0 < (v : ℝ) := div_pos hct (by positivity)
  have hset : {w : Config n d | t < configSupNorm w} =
      ⋃ p : Fin n × Fin d, {w : Config n d | t < |(w p.1).ofLp p.2|} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; rw [configSupNorm_def]
    split_ifs with h
    · refine ⟨fun hlt ↦ ?_, fun ⟨p, hp⟩ ↦ lt_of_lt_of_le hp (Finset.le_sup'
        (fun q : Fin n × Fin d ↦ |(w q.1).ofLp q.2|) (Finset.mem_univ p))⟩
      obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
        ⟨(⟨0, h.1⟩, ⟨0, h.2⟩), Finset.mem_univ _⟩ (fun q : Fin n × Fin d ↦ |(w q.1).ofLp q.2|)
      exact ⟨p, hp ▸ hlt⟩
    · exact absurd ⟨hn, hd⟩ h
  have hcoord : ∀ p : Fin n × Fin d,
      (xavierHeSingleWMeasure n d ctilde).real {w : Config n d | t < |(w p.1).ofLp p.2|} =
        (gaussianReal 0 v).real {y : ℝ | t < |y|} := fun p ↦ by
    have hm1 : Measurable fun w : Config n d ↦ |(w p.1).ofLp p.2| :=
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) p.2).comp (continuous_apply p.1)).abs.measurable
    have hpre : flatConfigEquiv n d ⁻¹' {w : Config n d | t < |(w p.1).ofLp p.2|} =
        (fun x : Fin n × Fin d → ℝ ↦ x p) ⁻¹' {y : ℝ | t < |y|} := rfl
    rw [xavierHeSingleWMeasure_eq_map_flat hct.le, measureReal_def, measureReal_def,
      Measure.map_apply (flatConfigEquiv n d).measurable (measurableSet_lt measurable_const hm1),
      hpre, ← Measure.map_apply (measurable_pi_apply p)
        (measurableSet_lt measurable_const continuous_abs.measurable),
      (measurePreserving_eval (fun _ : Fin n × Fin d ↦ gaussianReal 0 v) p).map_eq]
  have hexp_eq : -t ^ 2 / (2 * (v : ℝ)) = -(n * d : ℝ) * t ^ 2 / (2 * ctilde) := by
    change -t ^ 2 / (2 * (ctilde / (n * d : ℝ))) = _
    have hnd_ne : (n * d : ℝ) ≠ 0 := by positivity
    field_simp [hnd_ne, hct.ne']
  rw [hset]
  calc (xavierHeSingleWMeasure n d ctilde).real
        (⋃ p : Fin n × Fin d, {w : Config n d | t < |(w p.1).ofLp p.2|})
      ≤ ∑ p : Fin n × Fin d, (xavierHeSingleWMeasure n d ctilde).real
          {w : Config n d | t < |(w p.1).ofLp p.2|} := measureReal_iUnion_fintype_le _
    _ = ∑ _p : Fin n × Fin d, (gaussianReal 0 v).real {y : ℝ | t < |y|} :=
          Finset.sum_congr rfl fun p _ ↦ hcoord p
    _ ≤ ∑ _p : Fin n × Fin d, Real.exp (-t ^ 2 / (2 * (v : ℝ))) :=
          Finset.sum_le_sum fun _ _ ↦ measureReal_abs_gaussianReal_gt hv_pos ht
    _ = (n * d : ℝ) * Real.exp (-(n * d : ℝ) * t ^ 2 / (2 * ctilde)) := by simp [hexp_eq, mul_assoc]
    _ ≤ 2 * (n * d : ℝ) * Real.exp (-(n * d : ℝ) * t ^ 2 / (2 * ctilde)) := by
          linarith [show 0 ≤ (n * d : ℝ) * Real.exp (-(n * d : ℝ) * t ^ 2 / (2 * ctilde)) by
            positivity]

/-- Non-asymptotic upper bound on the probability that a single weight vector fails
`IsTypicalSingleWeight C ctilde`. -/
theorem measureReal_not_isTypicalSingleWeight_le {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    {ctilde C : ℝ} (hct : 0 < ctilde) (hC : 0 ≤ C) :
    (xavierHeSingleWMeasure n d ctilde).real {w | ¬ IsTypicalSingleWeight C ctilde w} ≤
      (Real.sqrt (Real.exp 1) / 2) ^ ((n * d : ℝ) / 2) +
        (2 / Real.exp 1) ^ ((n * d : ℝ) / 2) +
        2 * (n * d : ℝ) ^ (1 - C ^ 2 / (2 * ctilde)) := by
  set t : ℝ := C * Real.sqrt (Real.log (n * d : ℝ) / (n * d : ℝ))
  have hnd_gt1 : (1 : ℝ) < (n * d : ℝ) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hnd_pos : (0 : ℝ) < n * d := lt_trans zero_lt_one hnd_gt1
  have hsub : {w : Config n d | ¬ IsTypicalSingleWeight C ctilde w} ⊆
      {w | configNormSq w < ctilde / 2} ∪
        ({w | 2 * ctilde < configNormSq w} ∪ {w | t < configSupNorm w}) := by
    intro w hw; simp only [Set.mem_ofPred_eq, isTypicalSingleWeight_def, not_and, not_le] at hw
    by_cases h1 : configNormSq w < ctilde / 2
    · exact Or.inl h1
    · by_cases h2 : 2 * ctilde < configNormSq w
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (hw (not_lt.mp h1) (not_lt.mp h2)))
  have hexp_rpow : 2 * (n * d : ℝ) * Real.exp (-(n * d : ℝ) * t ^ 2 / (2 * ctilde)) =
      2 * (n * d : ℝ) ^ (1 - C ^ 2 / (2 * ctilde)) := by
    have hlog_nn : 0 ≤ Real.log (n * d : ℝ) := (Real.log_pos hnd_gt1).le
    rw [show -(n * d : ℝ) * t ^ 2 / (2 * ctilde) = -(C ^ 2 / (2 * ctilde)) * Real.log (n * d : ℝ)
        from by
      rw [show t ^ 2 = C ^ 2 * (Real.log (n * d : ℝ) / (n * d : ℝ)) from by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hnd_pos.le)]]
      field_simp [hnd_pos.ne', hct.ne'],
      mul_comm (-(C ^ 2 / (2 * ctilde))), Real.exp_mul, Real.exp_log hnd_pos, mul_assoc]
    congr 1; conv_lhs => lhs; rw [← Real.rpow_one (n * d : ℝ)]
    rw [← Real.rpow_add hnd_pos, ← sub_eq_add_neg]
  calc (xavierHeSingleWMeasure n d ctilde).real {w | ¬ IsTypicalSingleWeight C ctilde w}
      ≤ (xavierHeSingleWMeasure n d ctilde).real ({w | configNormSq w < ctilde / 2} ∪
          ({w | 2 * ctilde < configNormSq w} ∪ {w | t < configSupNorm w})) := measureReal_mono hsub
    _ ≤ (xavierHeSingleWMeasure n d ctilde).real {w | configNormSq w < ctilde / 2} +
          ((xavierHeSingleWMeasure n d ctilde).real {w | 2 * ctilde < configNormSq w} +
            (xavierHeSingleWMeasure n d ctilde).real {w | t < configSupNorm w}) := by
          refine (measureReal_union_le _ _).trans ?_; gcongr; exact measureReal_union_le _ _
    _ ≤ (Real.sqrt (Real.exp 1) / 2) ^ ((n * d : ℝ) / 2) +
          ((2 / Real.exp 1) ^ ((n * d : ℝ) / 2) +
            2 * (n * d : ℝ) * Real.exp (-(n * d : ℝ) * t ^ 2 / (2 * ctilde))) :=
          add_le_add (measureReal_configNormSq_lt_half_ctilde n d hct) (add_le_add
            (measureReal_configNormSq_gt_two_ctilde n d hct)
            (measureReal_configSupNorm_gt (by omega) hd hct (mul_nonneg hC (Real.sqrt_nonneg _))))
    _ = (Real.sqrt (Real.exp 1) / 2) ^ ((n * d : ℝ) / 2) +
          (2 / Real.exp 1) ^ ((n * d : ℝ) / 2) +
          2 * (n * d : ℝ) ^ (1 - C ^ 2 / (2 * ctilde)) := by rw [hexp_rpow, add_assoc]

private lemma sqrt_exp_one_div_two_lt_one : Real.sqrt (Real.exp 1) / 2 < 1 := by
  have hs2 : Real.sqrt (Real.exp 1) < 2 := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_lt_sqrt (Real.exp_pos 1).le
      (by norm_num; exact lt_trans Real.exp_one_lt_d9 (by norm_num))
  linarith

private lemma two_div_exp_one_lt_one : 2 / Real.exp 1 < 1 :=
  (div_lt_one (Real.exp_pos 1)).mpr
    (by have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith)

private lemma tendsto_rpow_mul_const_rpow_atTop {C' a : ℝ} {d : ℕ} (hd : 0 < d)
    (ha_pos : 0 < a) (ha_lt : a < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ C' * a ^ ((n * d : ℝ) / 2)) atTop (𝓝 0) := by
  set b : ℝ := (d : ℝ) / 2 * (-Real.log a)
  have hb : 0 < b := mul_pos (by positivity) (neg_pos.mpr (Real.log_neg ha_pos ha_lt))
  refine ((isLittleO_rpow_exp_pos_mul_atTop C' hb).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_log ha_pos]
  congr 1; rw [← Real.exp_mul]; congr 1; simp only [b]; ring

private lemma tendsto_rpow_mul_singleWeight_bound {d : ℕ} (hd : 0 < d)
    {ctilde C C' C₀ : ℝ} (hct : 0 < ctilde) (hC : 2 * ctilde * (max C' 0 + 1) < C ^ 2) :
    Tendsto (fun n : ℕ ↦ C₀ * (n : ℝ) ^ C' *
      ((Real.sqrt (Real.exp 1) / 2) ^ ((n * d : ℝ) / 2) +
        (2 / Real.exp 1) ^ ((n * d : ℝ) / 2) +
        2 * (n * d : ℝ) ^ (1 - C ^ 2 / (2 * ctilde)))) atTop (𝓝 0) := by
  have ht1 := tendsto_rpow_mul_const_rpow_atTop (C' := C') hd (by positivity)
    sqrt_exp_one_div_two_lt_one
  have ht2 := tendsto_rpow_mul_const_rpow_atTop (C' := C') hd (by positivity)
    two_div_exp_one_lt_one
  have ht3 : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ C' * (2 * (n * d : ℝ) ^ (1 - C ^ 2 / (2 * ctilde)))) atTop (𝓝 0) := by
    have hexp_neg : 0 < -(C' + (1 - C ^ 2 / (2 * ctilde))) := by
      have hdiv : max C' 0 + 1 < C ^ 2 / (2 * ctilde) := (lt_div_iff₀' (by positivity)).mpr hC
      linarith [le_max_left C' 0]
    have hmul : Tendsto (fun n : ℕ ↦ 2 * (d : ℝ) ^ (1 - C ^ 2 / (2 * ctilde)) *
        (n : ℝ) ^ (-(-(C' + (1 - C ^ 2 / (2 * ctilde)))))) atTop (𝓝 0) := by
      simpa [mul_zero] using
        (tendsto_const_nhds (x := 2 * (d : ℝ) ^ (1 - C ^ 2 / (2 * ctilde)))).mul
          ((tendsto_rpow_neg_atTop hexp_neg).comp tendsto_natCast_atTop_atTop)
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hn_pos : (0 : ℝ) < n := by positivity
    have hd_pos : (0 : ℝ) < d := by positivity
    rw [Real.mul_rpow hn_pos.le hd_pos.le, neg_neg, Real.rpow_add hn_pos]; ring
  exact (by simpa [mul_zero] using ((ht1.add ht2).add ht3).const_mul C₀ :
    Tendsto (fun n : ℕ ↦ C₀ * ((n : ℝ) ^ C' * (Real.sqrt (Real.exp 1) / 2) ^
      ((n * d : ℝ) / 2) + (n : ℝ) ^ C' * (2 / Real.exp 1) ^ ((n * d : ℝ) / 2) +
      (n : ℝ) ^ C' * (2 * (n * d : ℝ) ^ (1 - C ^ 2 / (2 * ctilde))))) atTop (𝓝 0)).congr
    fun n ↦ by ring

/-- As `n → ∞`, a Xavier/He single weight vector fails `IsTypicalSingleWeight C ctilde` with
probability tending to `0` whenever `C > √(2 ctilde)`. -/
theorem tendsto_measureReal_not_isTypicalSingleWeight {d : ℕ} (hd : 0 < d)
    {ctilde C : ℝ} (hct : 0 < ctilde) (hC : Real.sqrt (2 * ctilde) < C) :
    Tendsto (fun n ↦ (xavierHeSingleWMeasure n d ctilde).real
      {w | ¬ IsTypicalSingleWeight C ctilde w}) atTop (𝓝 0) := by
  have hC2 : 2 * ctilde * (max (0 : ℝ) 0 + 1) < C ^ 2 := by
    rw [max_self, zero_add, mul_one, ← Real.sq_sqrt (by positivity : 0 ≤ 2 * ctilde)]
    exact pow_lt_pow_left₀ hC (Real.sqrt_nonneg _) two_ne_zero
  have hsum := tendsto_rpow_mul_singleWeight_bound (C' := 0) (C₀ := 1) hd hct hC2
  simp only [Real.rpow_zero, one_mul] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact measureReal_not_isTypicalSingleWeight_le hn hd hct (le_trans (Real.sqrt_nonneg _) hC.le)

/-! ### Pairwise Separation Bound (`lem:deltalowerbound`) -/

private lemma measure_pi_gaussianReal_eq_withDensity (d : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun _ : Fin d ↦ gaussianReal 0 v) =
      volume.withDensity (fun y : Fin d → ℝ ↦ ∏ j : Fin d, gaussianPDF 0 v (y j)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : (fun y : Fin d → ℝ ↦
      (Set.univ.pi s).indicator (fun z ↦ ∏ j : Fin d, gaussianPDF 0 v (z j)) y) =
      fun y ↦ ∏ j : Fin d, (s j).indicator (gaussianPDF 0 v) (y j) := by
    ext y; by_cases hy : y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hy]
      exact Finset.prod_congr rfl fun j _ ↦
        (Set.indicator_of_mem (hy j (Set.mem_univ j)) (gaussianPDF 0 v)).symm
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
      obtain ⟨j₀, hj₀⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)).symm
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs), hind]
  have hprod := TauCeti.lintegral_fintype_prod_eq_prod
    (fun _ : Fin d ↦ (volume : Measure ℝ))
    (f := fun j u ↦ (s j).indicator (gaussianPDF 0 v) u)
    (fun j ↦ (measurable_gaussianPDF 0 v).indicator (hs j))
  change (∫⁻ x : Fin d → ℝ, ∏ j : Fin d, (s j).indicator (gaussianPDF 0 v) (x j)
    ∂Measure.pi fun _ : Fin d ↦ volume) = _
  rw [hprod]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [lintegral_indicator (hs j), gaussianReal_apply 0 hv (s j)]

private lemma measure_map_toLp_pi_gaussianReal_ball_le {d : ℕ} (hd : 0 < d) {v : ℝ≥0}
    (hv : 0 < (v : ℝ)) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 v).map (WithLp.toLp 2)) (Metric.ball x r) ≤
      (ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹)) ^ d *
        ((ENNReal.ofReal r) ^ d * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  set c : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹)
  have hpdf : ∀ y : ℝ, gaussianPDF 0 v y ≤ c := fun y ↦ by
    rw [gaussianPDF_def]; refine ENNReal.ofReal_le_ofReal ?_; rw [gaussianPDFReal_def]
    have hexp : Real.exp (-(y - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr <| by
      rw [sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y)) (by positivity)
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _)
  have hm_toLp : Measurable (@WithLp.toLp 2 (Fin d → ℝ)) :=
    (PiLp.volume_preserving_toLp (Fin d)).measurable
  have hdens : (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v)
      ((@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' Metric.ball x r) ≤
      c ^ d * volume ((@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' Metric.ball x r) := by
    rw [measure_pi_gaussianReal_eq_withDensity d (NNReal.coe_ne_zero.mp hv.ne'),
      withDensity_apply _ (measurableSet_ball.preimage hm_toLp)]
    calc ∫⁻ y in (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' Metric.ball x r,
          ∏ j : Fin d, gaussianPDF 0 v (y j) ∂volume
        ≤ ∫⁻ _ in (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' Metric.ball x r, c ^ d ∂volume :=
            lintegral_mono fun y ↦ (Finset.prod_le_prod fun j _ ↦ hpdf (y j)).trans_eq (by simp)
      _ = c ^ d * volume ((@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' Metric.ball x r) :=
            setLIntegral_const _ _
  have hvol_pre := (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (s := Metric.ball x r) measurableSet_ball.nullMeasurableSet
  have hvol_ball : volume (Metric.ball x r) =
      (ENNReal.ofReal r) ^ d * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [EuclideanSpace.volume_ball (Fin d) x r, EuclideanSpace.volume_ball (Fin d) 0 1,
      Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [Measure.map_apply hm_toLp measurableSet_ball]
  exact hdens.trans_eq (by rw [hvol_pre, hvol_ball])

private lemma card_filter_lt_pairs (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).card = Nat.choose n 2 := by
  have hIio : ∀ j : Fin n, Finset.univ.filter (fun i : Fin n ↦ i < j) = Finset.Iio j := fun j ↦ by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  have hsum : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).card =
      ∑ j : Fin n, (Finset.Iio j).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hIio j, Finset.card_filter]
  rw [hsum]; simp only [Fin.card_Iio]
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ x), Finset.sum_range_id, Nat.choose_two_right]

private lemma measure_pi_pair_add_smul_le {n d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ν] {M : ℝ≥0∞} {r : ℝ}
    (hball : ∀ x : EuclideanSpace ℝ (Fin d), ν (Metric.ball x r) ≤ M)
    {i j : Fin n} (hij : i ≠ j) (s : ℝ) :
    (Measure.pi fun _ : Fin n ↦ ν) {w | ‖w i + s • w j‖ < r} ≤ M := by
  have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ ν) hij
  have hs : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ‖p.1 + s • p.2‖ < r} :=
    measurableSet_lt (continuous_norm.measurable.comp
      (measurable_fst.add (measurable_snd.const_smul s))) measurable_const
  have hpre : (fun w : Fin n → EuclideanSpace ℝ (Fin d) ↦ (w i, w j)) ⁻¹'
      {p | ‖p.1 + s • p.2‖ < r} = {w | ‖w i + s • w j‖ < r} := rfl
  rw [← hpre, hmp.measure_preimage hs.nullMeasurableSet, Measure.prod_apply_symm hs]
  calc ∫⁻ y : EuclideanSpace ℝ (Fin d),
        ν ((fun x ↦ (x, y)) ⁻¹' {p | ‖p.1 + s • p.2‖ < r}) ∂ν
      = ∫⁻ y : EuclideanSpace ℝ (Fin d), ν (Metric.ball (-(s • y)) r) ∂ν :=
          lintegral_congr fun y ↦ congrArg ν (by ext x; simp [Metric.mem_ball, dist_eq_norm])
    _ ≤ ∫⁻ _y : EuclideanSpace ℝ (Fin d), M ∂ν := lintegral_mono fun y ↦ hball (-(s • y))
    _ = M := by simp

private lemma measureReal_pi_weightSep_lt {n d : ℕ} (hn : 2 ≤ n)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {M : ℝ≥0∞} (hM_lt_top : M < ⊤) {δ : ℝ}
    (hball : ∀ x : EuclideanSpace ℝ (Fin d), ν (Metric.ball x (2 * δ)) ≤ M) :
    (Measure.pi fun _ : Fin n ↦ ν).real {w | weightSep w < δ} ≤
      2 * (Nat.choose n 2 : ℝ) * M.toReal := by
  set pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)
  have hpairs_ne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩
  have hsub_union : {w : Config n d | weightSep w < δ} ⊆
      ⋃ p ∈ pairs, ({w : Config n d | ‖w p.1 - w p.2‖ < 2 * δ} ∪
        {w : Config n d | ‖w p.1 + w p.2‖ < 2 * δ}) := by
    intro w hw; rw [Set.mem_ofPred_eq, weightSep_def, dite_eq_left hn] at hw
    have hinf : pairs.inf' hpairs_ne (fun p ↦ min ‖w p.1 - w p.2‖ ‖w p.1 + w p.2‖) < 2 * δ := by
      linarith
    rw [Finset.inf'_lt_iff] at hinf; obtain ⟨p, hp, hp_lt⟩ := hinf
    exact Set.mem_iUnion₂.mpr ⟨p, hp, min_lt_iff.mp hp_lt⟩
  have hpair : ∀ p ∈ pairs, (Measure.pi fun _ : Fin n ↦ ν).real
      ({w : Config n d | ‖w p.1 - w p.2‖ < 2 * δ} ∪
        {w : Config n d | ‖w p.1 + w p.2‖ < 2 * δ}) ≤ 2 * M.toReal := fun p hp ↦ by
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
    have h1 : (Measure.pi fun _ : Fin n ↦ ν).real
        {w : Config n d | ‖w p.1 - w p.2‖ < 2 * δ} ≤ M.toReal := by
      rw [measureReal_def]; refine ENNReal.toReal_mono hM_lt_top.ne ?_
      simpa [← sub_eq_add_neg] using measure_pi_pair_add_smul_le ν hball hp_ne (-1)
    have h2 : (Measure.pi fun _ : Fin n ↦ ν).real
        {w : Config n d | ‖w p.1 + w p.2‖ < 2 * δ} ≤ M.toReal := by
      rw [measureReal_def]; refine ENNReal.toReal_mono hM_lt_top.ne ?_
      simpa [one_smul] using measure_pi_pair_add_smul_le ν hball hp_ne 1
    exact (measureReal_union_le _ _).trans (by linarith)
  calc
    (Measure.pi fun _ : Fin n ↦ ν).real {w | weightSep w < δ}
      ≤ (Measure.pi fun _ : Fin n ↦ ν).real
          (⋃ p ∈ pairs, ({w : Config n d | ‖w p.1 - w p.2‖ < 2 * δ} ∪
            {w : Config n d | ‖w p.1 + w p.2‖ < 2 * δ})) :=
          measureReal_mono hsub_union (measure_ne_top _ _)
    _ ≤ ∑ p ∈ pairs, (Measure.pi fun _ : Fin n ↦ ν).real
          ({w : Config n d | ‖w p.1 - w p.2‖ < 2 * δ} ∪
            {w : Config n d | ‖w p.1 + w p.2‖ < 2 * δ}) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ pairs, (2 * M.toReal) := Finset.sum_le_sum hpair
    _ = 2 * (Nat.choose n 2 : ℝ) * M.toReal := by
        rw [Finset.sum_const, card_filter_lt_pairs, nsmul_eq_mul]; ring

/-- Gaussian ball-density bound on the pairwise separation tail `P(weightSep w < δ)`. -/
theorem measureReal_weightSep_lt {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    {ctilde δ : ℝ} (hct : 0 < ctilde) (hδ : 0 ≤ δ) :
    (xavierHeSingleWMeasure n d ctilde).real {w | weightSep w < δ} ≤
      2 * (Nat.choose n 2 : ℝ) *
        (2 * (n * d : ℝ) * δ ^ 2 / (ctilde * Real.pi)) ^ ((d : ℝ) / 2) *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  set v : ℝ≥0 := ⟨ctilde / (n * d : ℝ), by positivity⟩
  set ν : Measure (EuclideanSpace ℝ (Fin d)) :=
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v).map (WithLp.toLp 2)
  have : IsProbabilityMeasure ν := inferInstance
  set M : ℝ≥0∞ :=
    (ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹)) ^ d *
      ((ENNReal.ofReal (2 * δ)) ^ d * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
  have hM_lt_top : M < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) measure_ball_lt_top)
  have hle := measureReal_pi_weightSep_lt hn ν hM_lt_top (δ := δ) fun x ↦
    measure_map_toLp_pi_gaussianReal_ball_le hd (div_pos hct (by positivity)) x (2 * δ)
  have hM_toReal : M.toReal =
      (2 * (n * d : ℝ) * δ ^ 2 / (ctilde * Real.pi)) ^ ((d : ℝ) / 2) *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
    rw [show M = _ * (_ * _) from rfl, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ← mul_assoc, ← mul_pow,
      ← Real.rpow_natCast ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (2 * δ)) d]
    conv_lhs =>
      lhs; rw [show (d : ℝ) = (2 : ℝ) * ((d : ℝ) / 2) by ring, Real.rpow_mul (by positivity),
        Real.rpow_two]
    congr 2; rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    change (2 * Real.pi * (ctilde / (n * d : ℝ)))⁻¹ * (2 * δ) ^ 2 = _
    have hnd_ne : (n * d : ℝ) ≠ 0 := by positivity
    field_simp [hnd_ne, hct.ne', Real.pi_ne_zero]
  rw [xavierHeSingleWMeasure_eq_of_nonneg hct.le]
  refine hle.trans_eq ?_; rw [hM_toReal]; ring

/-- As `n → ∞`, a Xavier/He single weight vector fails `IsTypicalSep (concreteDelta d)` with
probability tending to `0`. -/
theorem tendsto_measureReal_not_isTypicalSep_concreteDelta {d : ℕ} (hd : 0 < d)
    {ctilde : ℝ} (hct : 0 < ctilde) :
    Tendsto (fun n ↦ (xavierHeSingleWMeasure n d ctilde).real
      {w | ¬ IsTypicalSep (concreteDelta d) w}) atTop (𝓝 0) := by
  let K : ℝ := 2 * (2 * (d : ℝ) / (ctilde * Real.pi)) ^ ((d : ℝ) / 2) *
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hbound : ∀ᶠ n in atTop,
      (xavierHeSingleWMeasure n d ctilde).real {w | ¬ IsTypicalSep (concreteDelta d) w} ≤
        K * (Real.log (n : ℝ)) ^ (-(d : ℝ) / 2) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [show {w : Config n d | ¬ IsTypicalSep (concreteDelta d) w} =
        {w | weightSep w < concreteDelta d n} from by ext w; simp [isTypicalSep_def, not_le]]
    have hlem := measureReal_weightSep_lt hn hd hct (concreteDelta_nonneg d n)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hd_pos : (0 : ℝ) < d := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hdelta_sq : (concreteDelta d n) ^ 2 =
        (n : ℝ) ^ (-(1 + 4 / (d : ℝ))) / Real.log (n : ℝ) := by
      rw [concreteDelta_def, ite_eq_left hn, div_pow, Real.sq_sqrt hlog_pos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 2; ring
    have hrpow_split :
        (2 * (n * d : ℝ) * (concreteDelta d n) ^ 2 / (ctilde * Real.pi)) ^ ((d : ℝ) / 2) =
          (2 * (d : ℝ) / (ctilde * Real.pi)) ^ ((d : ℝ) / 2) *
            ((n : ℝ) ^ (-2 : ℝ) * (Real.log (n : ℝ)) ^ (-(d : ℝ) / 2)) := by
      have hn_pow : (n : ℝ) * (n : ℝ) ^ (-(1 + 4 / (d : ℝ))) = (n : ℝ) ^ (-4 / (d : ℝ)) := by
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [mul_assoc 2 (n * d : ℝ), show (n * d : ℝ) * (concreteDelta d n) ^ 2 =
          (d : ℝ) * ((n : ℝ) ^ (-4 / (d : ℝ)) / Real.log (n : ℝ)) from by
            rw [hdelta_sq, mul_div_assoc', mul_comm (n : ℝ) (d : ℝ), mul_assoc, hn_pow,
              mul_div_assoc],
        show 2 * ((d : ℝ) * ((n : ℝ) ^ (-4 / (d : ℝ)) / Real.log (n : ℝ))) / (ctilde * Real.pi) =
          (2 * (d : ℝ) / (ctilde * Real.pi)) *
            ((n : ℝ) ^ (-4 / (d : ℝ)) * (Real.log (n : ℝ))⁻¹) by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) (inv_nonneg.mpr hlog_pos.le),
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg_one (Real.log (n : ℝ)),
        ← Real.rpow_mul hlog_pos.le]
      congr 2; · congr 1; field_simp [hd_pos.ne']; ring
      · congr 1; ring
    have hchoose : (Nat.choose n 2 : ℝ) * (n : ℝ) ^ (-2 : ℝ) ≤ 1 := by
      have hc : (Nat.choose n 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [Nat.choose_two_right]
        exact_mod_cast (Nat.div_le_self _ _).trans
          (by rw [sq]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1))
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast,
        ← div_eq_mul_inv]; exact (div_le_one (by positivity)).mpr hc
    refine hlem.trans ?_
    rw [hrpow_split, show 2 * (Nat.choose n 2 : ℝ) * ((2 * (d : ℝ) / (ctilde * Real.pi)) ^
        ((d : ℝ) / 2) * ((n : ℝ) ^ (-2 : ℝ) * (Real.log (n : ℝ)) ^ (-(d : ℝ) / 2))) *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal =
        ((Nat.choose n 2 : ℝ) * (n : ℝ) ^ (-2 : ℝ)) *
          (K * (Real.log (n : ℝ)) ^ (-(d : ℝ) / 2)) by simp only [K]; ring]
    exact mul_le_of_le_one_left (by positivity) hchoose
  have ht_log : Tendsto (fun n : ℕ ↦ K * (Real.log (n : ℝ)) ^ (-(d : ℝ) / 2)) atTop (𝓝 0) := by
    simpa [Function.comp_apply, neg_div, mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (d : ℝ) / 2)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_log
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound

/-! ### High-Probability Typicality and Two-Sided Bounds (`lem:highprob`, `\eqref{whp}`) -/

/-- Upper bound on the conditional expectation over `a` when all neurons in `W` satisfy
`IsTypicalSingleWeight C ctilde` and single-neuron norms are bounded by `U`. -/
theorem condExp_antisym_twoLayerNN_le_of_forall {m n d : ℕ} (hm : 0 < m)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {τ : ℝ → ℂ} {W : Fin m → Config n d} {b C ctilde U : ℝ} {δ : ℕ → ℝ}
    (hct : 0 ≤ ctilde) (hW : IsTypicalWeightMat C ctilde δ W)
    (hmem : ∀ k : Fin m, MemLp (singleNeuron τ (W k) b) 2 (prodMeasure ρ))
    (hU : ∀ w : Config n d, IsTypicalSingleWeight C ctilde w →
      rhoNormSq ρ (antisym (singleNeuron τ w b)) ≤ U) :
    ∫ a : Fin m → ℝ,
      rhoNormSq ρ (antisym (twoLayerNN τ W a (fun _ ↦ b))) ∂(xavierHeAMeasure m ctilde) ≤
      ctilde * U := by
  rw [condExp_antisym_twoLayerNN ρ W (fun _ ↦ b) hmem hct]
  have hsum : ∑ k : Fin m, rhoNormSq ρ (antisym (singleNeuron τ (W k) b)) ≤ (m : ℝ) * U :=
    (Finset.sum_le_sum fun k _ ↦ hU (W k) (hW.1 k)).trans_eq (by simp)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hm_ne])

/-- Lower bound on the conditional expectation over `a` when `W` satisfies `IsTypicalWeightMat`
and single-neuron norms on the typical well-separated locus are bounded below by `L`. -/
theorem le_condExp_antisym_twoLayerNN_of_forall {m n d : ℕ} (hm : 0 < m)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {τ : ℝ → ℂ} {W : Fin m → Config n d} {b C ctilde L : ℝ} {δ : ℕ → ℝ}
    (hct : 0 ≤ ctilde) (hW : IsTypicalWeightMat C ctilde δ W)
    (hmem : ∀ k : Fin m, MemLp (singleNeuron τ (W k) b) 2 (prodMeasure ρ))
    (hL : ∀ w : Config n d, IsTypicalSingleWeight C ctilde w → IsTypicalSep δ w →
      L ≤ rhoNormSq ρ (antisym (singleNeuron τ w b))) :
    (ctilde / 2) * L ≤
      ∫ a : Fin m → ℝ,
        rhoNormSq ρ (antisym (twoLayerNN τ W a (fun _ ↦ b))) ∂(xavierHeAMeasure m ctilde) := by
  rw [condExp_antisym_twoLayerNN ρ W (fun _ ↦ b) hmem hct]
  by_cases hL_nn : 0 ≤ L
  · obtain ⟨s, hs_card, hs_mem⟩ := hW.2
    have hsum_s : (s.card : ℝ) * L ≤
        ∑ k : Fin m, rhoNormSq ρ (antisym (singleNeuron τ (W k) b)) :=
      (by simp : (s.card : ℝ) * L = ∑ _k ∈ s, L).trans_le
        ((Finset.sum_le_sum fun k hk ↦ hL (W k) (hW.1 k) (hs_mem k hk)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
            fun k _ _ ↦ rhoNormSq_nonneg ρ _))
    have hm_half : (m : ℝ) / 2 ≤ s.card := by
      have : (m : ℝ) ≤ 2 * (s.card : ℝ) := by exact_mod_cast hs_card
      linarith
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    calc (ctilde / 2) * L = (ctilde / (m : ℝ)) * (((m : ℝ) / 2) * L) := by field_simp [hm_ne]
      _ ≤ (ctilde / (m : ℝ)) * ((s.card : ℝ) * L) := by gcongr
      _ ≤ (ctilde / (m : ℝ)) * ∑ k : Fin m, rhoNormSq ρ (antisym (singleNeuron τ (W k) b)) := by
          gcongr
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hL_nn)).trans
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ rhoNormSq_nonneg ρ _))

/-- Two-sided typicality bounds on the conditional expectation over `a` in terms of `sInf` and
`sSup` of single-neuron antisymmetrized `L^2(ρ_n)` norms. -/
theorem condExp_antisym_twoLayerNN_typical_bounds {m n d : ℕ} (hm : 0 < m)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {τ : ℝ → ℂ} {W : Fin m → Config n d} {b C ctilde : ℝ} {δ : ℕ → ℝ}
    (hct : 0 ≤ ctilde) (hW : IsTypicalWeightMat C ctilde δ W)
    (hmem : ∀ k : Fin m, MemLp (singleNeuron τ (W k) b) 2 (prodMeasure ρ))
    (hbdd : BddAbove ((fun w : Config n d ↦ rhoNormSq ρ (antisym (singleNeuron τ w b))) ''
      {w | IsTypicalSingleWeight C ctilde w})) :
    (ctilde / 2) * sInf ((fun w : Config n d ↦ rhoNormSq ρ (antisym (singleNeuron τ w b))) ''
      {w | IsTypicalSingleWeight C ctilde w ∧ IsTypicalSep δ w}) ≤
      ∫ a : Fin m → ℝ,
        rhoNormSq ρ (antisym (twoLayerNN τ W a (fun _ ↦ b))) ∂(xavierHeAMeasure m ctilde) ∧
    ∫ a : Fin m → ℝ,
      rhoNormSq ρ (antisym (twoLayerNN τ W a (fun _ ↦ b))) ∂(xavierHeAMeasure m ctilde) ≤
      ctilde * sSup ((fun w : Config n d ↦ rhoNormSq ρ (antisym (singleNeuron τ w b))) ''
        {w | IsTypicalSingleWeight C ctilde w}) := by
  refine ⟨le_condExp_antisym_twoLayerNN_of_forall hm ρ hct hW hmem fun w hw hsep ↦
      csInf_le ⟨0, ?_⟩ ⟨w, ⟨hw, hsep⟩, rfl⟩,
    condExp_antisym_twoLayerNN_le_of_forall hm ρ hct hW hmem fun w hw ↦
      le_csSup hbdd ⟨w, hw, rfl⟩⟩
  rintro _ ⟨v, _, rfl⟩; exact rhoNormSq_nonneg ρ _

private lemma measureReal_pi_not_half_mem_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {A : Set α} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin m ↦ μ).real
        {W : Fin m → α | ¬ ∃ s : Finset (Fin m), m ≤ 2 * s.card ∧ ∀ k ∈ s, W k ∈ A} ≤
      2 * μ.real Aᶜ := by
  classical
  let X : (Fin m → α) → ℝ := fun W ↦ ∑ k : Fin m, Aᶜ.indicator (fun _ ↦ (1 : ℝ)) (W k)
  have hX_nonneg : 0 ≤ᵐ[Measure.pi fun _ : Fin m ↦ μ] X :=
    ae_of_all _ fun W ↦ Finset.sum_nonneg fun k _ ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one
  have hX_int : Integrable X (Measure.pi fun _ : Fin m ↦ μ) := integrable_finsetSum _ fun k _ ↦
    integrable_comp_eval (μ := fun _ : Fin m ↦ μ) ((integrable_const (1 : ℝ)).indicator hA.compl)
  have hX_integral : ∫ W : Fin m → α, X W ∂(Measure.pi fun _ : Fin m ↦ μ) =
      (m : ℝ) * μ.real Aᶜ := by
    rw [integral_finsetSum _ fun k _ ↦ integrable_comp_eval (μ := fun _ : Fin m ↦ μ)
      ((integrable_const (1 : ℝ)).indicator hA.compl)]
    simp_rw [integral_comp_eval (μ := fun _ : Fin m ↦ μ)
      (((measurable_const : Measurable fun _ : α ↦ (1 : ℝ)).indicator
        hA.compl).aestronglyMeasurable),
      integral_indicator hA.compl, setIntegral_const, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsub : {W : Fin m → α | ¬ ∃ s : Finset (Fin m), m ≤ 2 * s.card ∧ ∀ k ∈ s, W k ∈ A} ⊆
      {W : Fin m → α | (m : ℝ) / 2 ≤ X W} := by
    intro W hW; simp only [Set.mem_ofPred_eq] at hW ⊢
    let sGood := Finset.univ.filter (fun k : Fin m ↦ W k ∈ A)
    let sBad := Finset.univ.filter (fun k : Fin m ↦ W k ∉ A)
    have hbad_lt : ¬ m ≤ 2 * sGood.card := fun hle ↦
      hW ⟨sGood, hle, fun k hk ↦ (Finset.mem_filter.mp hk).2⟩
    have hsum_card : sGood.card + sBad.card = m := by
      simpa [sGood, sBad] using
        Finset.card_filter_add_card_filter_not (fun k : Fin m ↦ W k ∈ A) (s := Finset.univ)
    have h2r : (m : ℝ) ≤ 2 * (sBad.card : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * sBad.card)
    rw [show X W = (sBad.card : ℝ) by simp [X, sBad, Finset.card_filter, Set.indicator_apply]]
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hX_nonneg hX_int ((m : ℝ) / 2)
  rw [hX_integral] at hmarkov
  have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hdiv := div_le_div_of_nonneg_right hmarkov hm_pos.le
  rw [mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
  exact (measureReal_mono hsub).trans (hdiv.trans_eq (by field_simp [hm_ne]))

private lemma tendsto_measureReal_one_of_not_tendsto_zero {α : ℕ → Type*}
    [∀ n, MeasurableSpace (α n)] (μ : ∀ n, Measure (α n)) [∀ n, IsProbabilityMeasure (μ n)]
    {S : ∀ n, Set (α n)} (hS : ∀ n, MeasurableSet (S n))
    (hfail : Tendsto (fun n ↦ (μ n).real {x | x ∉ S n}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ n).real (S n)) atTop (𝓝 1) := by
  have heq : (fun n ↦ (μ n).real (S n)) = fun n ↦ 1 - (μ n).real {x | x ∉ S n} := by
    ext n; have hc := measureReal_compl (μ := μ n) (hS n)
    have hu : (μ n).real Set.univ = 1 := by simp
    rw [hu] at hc; change (μ n).real (S n) = 1 - (μ n).real (S n)ᶜ; linarith
  rw [heq]; simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hfail

private lemma measurableSet_exists_half_card {m : ℕ} {α : Type*} [MeasurableSpace α]
    {A : Set α} (hA : MeasurableSet A) :
    MeasurableSet {W : Fin m → α | ∃ s : Finset (Fin m), m ≤ 2 * s.card ∧ ∀ k ∈ s, W k ∈ A} := by
  classical
  rw [show {W : Fin m → α | ∃ s : Finset (Fin m), m ≤ 2 * s.card ∧ ∀ k ∈ s, W k ∈ A} =
      {W : Fin m → α | m ≤ 2 * (Finset.univ.filter (fun k : Fin m ↦ W k ∈ A)).card} from by
    ext W; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨s, hc, hs⟩ ↦ hc.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun k hk ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hs k hk⟩)),
      fun hc ↦ ⟨Finset.univ.filter (fun k : Fin m ↦ W k ∈ A), hc,
        fun k hk ↦ (Finset.mem_filter.mp hk).2⟩⟩]
  exact measurableSet_le measurable_const (measurable_const.mul (measurable_filter_card_mem hA))

/-- For any polynomial width bound `m(n) ≤ C_m n^{C'}` and large enough `C`, a Xavier/He weight
matrix `W` satisfies `IsTypicalWeightMat C ctilde (concreteDelta d)` with probability tending
to `1` as `n → ∞`. -/
theorem tendsto_measureReal_isTypicalWeightMat_of_lt {d : ℕ} (hd : 0 < d)
    {ctilde C C' : ℝ} (hct : 0 < ctilde) (hC : 2 * ctilde * (max C' 0 + 1) < C ^ 2)
    (hC_nn : 0 ≤ C) {m : ℕ → ℕ}
    (hm : ∃ C_m : ℝ, ∀ᶠ n in atTop, (m n : ℝ) ≤ C_m * (n : ℝ) ^ C') :
    Tendsto (fun n ↦ (xavierHeWMeasure (m n) n d ctilde).real
      {W | IsTypicalWeightMat C ctilde (concreteDelta d) W}) atTop (𝓝 1) := by
  obtain ⟨C_m, hCm⟩ := hm
  let C₀ : ℝ := max C_m 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
  have hm' : ∀ᶠ n in atTop, (m n : ℝ) ≤ C₀ * (n : ℝ) ^ C' := by
    filter_upwards [hCm, eventually_ge_atTop 1] with n hn_le _
    exact hn_le.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
  let p_typ : ℕ → ℝ := fun n ↦
    (xavierHeSingleWMeasure n d ctilde).real {w | ¬ IsTypicalSingleWeight C ctilde w}
  let p_sep : ℕ → ℝ := fun n ↦
    (xavierHeSingleWMeasure n d ctilde).real {w | ¬ IsTypicalSep (concreteDelta d) w}
  have hbound : ∀ᶠ n in atTop,
      (xavierHeWMeasure (m n) n d ctilde).real
          {W | ¬ IsTypicalWeightMat C ctilde (concreteDelta d) W} ≤
        C₀ * (n : ℝ) ^ C' * ((Real.sqrt (Real.exp 1) / 2) ^ ((n * d : ℝ) / 2) +
          (2 / Real.exp 1) ^ ((n * d : ℝ) / 2) +
          2 * (n * d : ℝ) ^ (1 - C ^ 2 / (2 * ctilde))) + 2 * p_sep n := by
    filter_upwards [hm', eventually_ge_atTop 2] with n hn_m hn2
    have hsub : {W : Fin (m n) → Config n d | ¬ IsTypicalWeightMat C ctilde (concreteDelta d) W} ⊆
        (⋃ k : Fin (m n), {W | ¬ IsTypicalSingleWeight C ctilde (W k)}) ∪
          {W | ¬ ∃ s : Finset (Fin (m n)),
            m n ≤ 2 * s.card ∧ ∀ k ∈ s, IsTypicalSep (concreteDelta d) (W k)} := by
      intro W hW; simp only [Set.mem_ofPred_eq, isTypicalWeightMat_def, not_and] at hW
      by_cases h1 : ∀ k : Fin (m n), IsTypicalSingleWeight C ctilde (W k)
      · exact Or.inr (hW h1)
      · obtain ⟨k, hk⟩ := not_forall.mp h1; exact Or.inl (Set.mem_iUnion.mpr ⟨k, hk⟩)
    have hpart1 : (xavierHeWMeasure (m n) n d ctilde).real
          (⋃ k : Fin (m n), {W | ¬ IsTypicalSingleWeight C ctilde (W k)}) ≤
        (m n : ℝ) * p_typ n := by
      have hrow : ∀ k : Fin (m n), (xavierHeWMeasure (m n) n d ctilde).real
          {W | ¬ IsTypicalSingleWeight C ctilde (W k)} = p_typ n := fun k ↦ by
        simp only [p_typ, xavierHeWMeasure_def, measureReal_def]
        rw [← (by rfl : (fun W : Fin (m n) → Config n d ↦ W k) ⁻¹'
            {w | ¬ IsTypicalSingleWeight C ctilde w} =
            {W | ¬ IsTypicalSingleWeight C ctilde (W k)}),
          ← Measure.map_apply (measurable_pi_apply k)
            (measurableSet_isTypicalSingleWeight n d C ctilde).compl,
          (measurePreserving_eval
            (fun _ : Fin (m n) ↦ xavierHeSingleWMeasure n d ctilde) k).map_eq]
      exact (measureReal_iUnion_fintype_le _).trans_eq (by simp [hrow])
    have hpart2 : (xavierHeWMeasure (m n) n d ctilde).real {W | ¬ ∃ s : Finset (Fin (m n)),
          m n ≤ 2 * s.card ∧ ∀ k ∈ s, IsTypicalSep (concreteDelta d) (W k)} ≤ 2 * p_sep n := by
      rcases Nat.eq_zero_or_pos (m n) with hm0 | hm_pos
      · rw [show {W : Fin (m n) → Config n d | ¬ ∃ s : Finset (Fin (m n)),
            m n ≤ 2 * s.card ∧ ∀ k ∈ s, IsTypicalSep (concreteDelta d) (W k)} = ∅ from by
          ext W; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
          exact ⟨∅, by simp [hm0], fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩,
          measureReal_empty]; positivity
      · rw [xavierHeWMeasure_def]
        exact measureReal_pi_not_half_mem_le (xavierHeSingleWMeasure n d ctilde) hm_pos
          (measurableSet_isTypicalSep n d (concreteDelta d))
    have htyp := measureReal_not_isTypicalSingleWeight_le hn2 hd hct hC_nn
    calc
      (xavierHeWMeasure (m n) n d ctilde).real
          {W | ¬ IsTypicalWeightMat C ctilde (concreteDelta d) W}
        ≤ (xavierHeWMeasure (m n) n d ctilde).real
            (⋃ k : Fin (m n), {W | ¬ IsTypicalSingleWeight C ctilde (W k)}) +
            (xavierHeWMeasure (m n) n d ctilde).real {W | ¬ ∃ s : Finset (Fin (m n)),
              m n ≤ 2 * s.card ∧ ∀ k ∈ s, IsTypicalSep (concreteDelta d) (W k)} :=
            (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ (m n : ℝ) * p_typ n + 2 * p_sep n := add_le_add hpart1 hpart2
      _ ≤ C₀ * (n : ℝ) ^ C' * ((Real.sqrt (Real.exp 1) / 2) ^ ((n * d : ℝ) / 2) +
            (2 / Real.exp 1) ^ ((n * d : ℝ) / 2) +
            2 * (n * d : ℝ) ^ (1 - C ^ 2 / (2 * ctilde))) + 2 * p_sep n := by gcongr
  have hsum := (tendsto_rpow_mul_singleWeight_bound (C' := C') (C₀ := C₀) hd hct hC).add
    (by simpa [mul_zero] using
      (tendsto_measureReal_not_isTypicalSep_concreteDelta hd hct).const_mul 2 :
      Tendsto (fun n ↦ 2 * p_sep n) atTop (𝓝 0))
  rw [add_zero] at hsum
  exact tendsto_measureReal_one_of_not_tendsto_zero (fun n ↦ xavierHeWMeasure (m n) n d ctilde)
    (fun n ↦ measurableSet_isTypicalWeightMat (m n) n d C ctilde (concreteDelta d))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound)

/-- Existence of a uniform constant `C > 1` ensuring high-probability typicality of `W` for any
polynomially bounded width `m(n) ≤ C_m n^{C'}`. -/
theorem exists_const_tendsto_measureReal_isTypicalWeightMat
    {d : ℕ} (hd : 0 < d) {ctilde : ℝ} (hct : 0 < ctilde) (C' : ℝ) :
    ∃ C > (1 : ℝ), ∀ (m : ℕ → ℕ),
      (∃ C_m : ℝ, ∀ᶠ n in atTop, (m n : ℝ) ≤ C_m * (n : ℝ) ^ C') →
      Tendsto (fun n ↦ (xavierHeWMeasure (m n) n d ctilde).real
        {W | IsTypicalWeightMat C ctilde (concreteDelta d) W}) atTop (𝓝 1) := by
  let C : ℝ := max 2 (Real.sqrt (2 * ctilde * (max C' 0 + 2)))
  refine ⟨C, lt_of_lt_of_le one_lt_two (le_max_left _ _), fun m hm ↦ ?_⟩
  have hsq : 2 * ctilde * (max C' 0 + 2) ≤ C ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
  exact tendsto_measureReal_isTypicalWeightMat_of_lt hd hct (by nlinarith)
    (le_trans zero_le_two (le_max_left _ _)) hm

/-- Without polynomial width restriction on `m(n) > 0`, at least half of the neurons satisfy both
`IsTypicalSingleWeight C ctilde` and `IsTypicalSep (concreteDelta d)` with probability tending
to `1` as `n → ∞` whenever `C > √(2 ctilde)`. -/
theorem tendsto_measureReal_half_typical_and_sep {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    {d : ℕ} (hd : 0 < d) {ctilde C : ℝ} (hct : 0 < ctilde)
    (hC : Real.sqrt (2 * ctilde) < C) :
    Tendsto (fun n ↦ (xavierHeWMeasure (m n) n d ctilde).real
      {W | ∃ s : Finset (Fin (m n)), m n ≤ 2 * s.card ∧
        ∀ k ∈ s, IsTypicalSingleWeight C ctilde (W k) ∧ IsTypicalSep (concreteDelta d) (W k)})
      atTop (𝓝 1) := by
  let A : ∀ n : ℕ, Set (Config n d) := fun n ↦
    {w | IsTypicalSingleWeight C ctilde w ∧ IsTypicalSep (concreteDelta d) w}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    (measurableSet_isTypicalSingleWeight n d C ctilde).inter
      (measurableSet_isTypicalSep n d (concreteDelta d))
  have hfail_le : ∀ n : ℕ, (xavierHeWMeasure (m n) n d ctilde).real
      {W | ¬ ∃ s : Finset (Fin (m n)), m n ≤ 2 * s.card ∧ ∀ k ∈ s, W k ∈ A n} ≤
      2 * ((xavierHeSingleWMeasure n d ctilde).real {w | ¬ IsTypicalSingleWeight C ctilde w} +
        (xavierHeSingleWMeasure n d ctilde).real {w | ¬ IsTypicalSep (concreteDelta d) w}) := by
    intro n; rw [xavierHeWMeasure_def]
    refine (measureReal_pi_not_half_mem_le (xavierHeSingleWMeasure n d ctilde) (hm n)
      (hA_meas n)).trans ?_
    gcongr
    rw [show (A n)ᶜ = {w | ¬ IsTypicalSingleWeight C ctilde w} ∪
      {w | ¬ IsTypicalSep (concreteDelta d) w} from by ext w; simp [A]; tauto]
    exact measureReal_union_le _ _
  have hrhs : Tendsto (fun n ↦ 2 *
      ((xavierHeSingleWMeasure n d ctilde).real {w | ¬ IsTypicalSingleWeight C ctilde w} +
        (xavierHeSingleWMeasure n d ctilde).real {w | ¬ IsTypicalSep (concreteDelta d) w}))
      atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_measureReal_not_isTypicalSingleWeight hd hct hC).add
      (tendsto_measureReal_not_isTypicalSep_concreteDelta hd hct)).const_mul 2
  exact tendsto_measureReal_one_of_not_tendsto_zero (fun n ↦ xavierHeWMeasure (m n) n d ctilde)
    (fun n ↦ measurableSet_exists_half_card (hA_meas n))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall hfail_le))

/-! ### Non-Vacuity Witnesses -/

/-- Explicit witness establishing non-vacuity of `IsTypicalSingleWeight C ctilde` for all
`n ≥ 3`, `d ≥ 1`, `ctilde > 0`, and `C ≥ √ctilde`. -/
theorem exists_isTypicalSingleWeight {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d)
    {ctilde C : ℝ} (hct : 0 < ctilde) (hC : Real.sqrt ctilde ≤ C) :
    ∃ w : Config n d, IsTypicalSingleWeight C ctilde w := by
  let c : ℝ := Real.sqrt (ctilde / (n * d : ℝ))
  let w : Config n d := fun _ ↦ WithLp.toLp 2 (fun _ : Fin d ↦ c)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  have hnd_ge3 : (3 : ℝ) ≤ (n * d : ℝ) := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hnorm_sq : configNormSq w = ctilde := by
    rw [configNormSq_def]
    simp_rw [fun i : Fin n ↦ show ‖w i‖ ^ 2 = (d : ℝ) * c ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [w],
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sq_sqrt (div_nonneg hct.le (by positivity))]; field_simp [hn_pos.ne', hd_pos.ne']
  have hlog_ge1 : 1 ≤ Real.log (n * d : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      ((le_trans Real.exp_one_lt_d9.le (by norm_num)).trans hnd_ge3)
  have hsup_eq : configSupNorm w = c := by
    rw [configSupNorm_def, dite_eq_left ⟨by omega, by omega⟩]
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_of_eq (abs_of_nonneg (Real.sqrt_nonneg _)))
      (Finset.le_sup'_of_le _ (Finset.mem_univ (⟨0, by omega⟩, ⟨0, by omega⟩)) (le_abs_self _))
  have hC_nn : 0 ≤ C := le_trans (Real.sqrt_nonneg _) hC
  refine ⟨w, ?_⟩
  rw [isTypicalSingleWeight_def, hnorm_sq]
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hsup_eq, show c = Real.sqrt ctilde * Real.sqrt (1 / (n * d : ℝ)) from by
    rw [← Real.sqrt_mul hct.le, mul_one_div]]
  gcongr

/-- Concrete witness on `Config 4 1` satisfying both `IsTypicalSingleWeight C ctilde` and
`IsTypicalSep (concreteDelta 1)` whenever `ctilde ≥ 1` and `C ≥ max 3 (2 √ctilde)`. -/
theorem exists_isTypicalSingleWeight_and_sep_four_one {ctilde C : ℝ}
    (hct : 1 ≤ ctilde) (hC : max 3 (2 * Real.sqrt ctilde) ≤ C) :
    ∃ w : Config 4 1, IsTypicalSingleWeight C ctilde w ∧ IsTypicalSep (concreteDelta 1) w := by
  let c : ℝ := Real.sqrt (ctilde / 30)
  let w : Config 4 1 := fun i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ c * ((i : ℝ) + 1))
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hlog4 : 1 ≤ Real.log (4 : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by norm_num))
  refine ⟨w, ?_, ?_⟩
  · have hnorm_sq : configNormSq w = ctilde := by
      rw [configNormSq_def]
      simp_rw [fun i : Fin 4 ↦ show ‖w i‖ ^ 2 = c ^ 2 * ((i : ℝ) + 1) ^ 2 by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [w, mul_pow], ← Finset.mul_sum]
      rw [show (∑ i : Fin 4, ((i : ℝ) + 1) ^ 2) = 30 by norm_num [Fin.sum_univ_four],
        Real.sq_sqrt (by positivity)]; ring
    have hsup_bdd : configSupNorm w ≤ 4 * c := by
      rw [configSupNorm_def, dite_eq_left ⟨by omega, by omega⟩]
      refine Finset.sup'_le _ _ fun p _ ↦ ?_
      have hp_le : ((p.1 : ℝ) + 1) ≤ 4 := by
        have : (p.1 : ℕ) < 4 := p.1.isLt; exact_mod_cast (by omega : (p.1 : ℕ) + 1 ≤ 4)
      rw [show |(w p.1).ofLp p.2| = c * ((p.1 : ℝ) + 1) from
        abs_of_nonneg (mul_nonneg hc_nn (by positivity))]; nlinarith
    have h4c : 4 * c ≤ Real.sqrt ctilde := by
      rw [show (4 : ℝ) * c = Real.sqrt (16 / 30 * ctilde) from by
        rw [show (4 : ℝ) = Real.sqrt 16 from (Real.sqrt_sq (by norm_num)).symm.trans (by norm_num),
          ← Real.sqrt_mul (by norm_num)]; congr 1; ring]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt_lb : 1 / 2 ≤ Real.sqrt (Real.log ((4 : ℕ) * (1 : ℕ) : ℝ) /
        ((4 : ℕ) * (1 : ℕ) : ℝ)) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) from
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans (by norm_num)]
      refine Real.sqrt_le_sqrt ?_; norm_num; linarith [hlog4]
    have hC_nn : 0 ≤ C := le_trans (by positivity) hC
    have hC_half : Real.sqrt ctilde ≤ C / 2 := by
      have : 2 * Real.sqrt ctilde ≤ C := le_trans (le_max_right _ _) hC; linarith
    rw [isTypicalSingleWeight_def, hnorm_sq]
    refine ⟨by linarith, by linarith, hsup_bdd.trans (h4c.trans (hC_half.trans ?_))⟩
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hsqrt_lb hC_nn
  · rw [isTypicalSep_def]
    have hsep_lb : c / 2 ≤ weightSep w := by
      rw [weightSep_def, dite_eq_left (by omega : 2 ≤ 4)]
      have hinf : c ≤ ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p ↦ p.1 < p.2)).inf'
          ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
          (fun p ↦ min ‖w p.1 - w p.2‖ ‖w p.1 + w p.2‖) := by
        refine Finset.le_inf' _ _ fun p hp ↦ ?_
        have hp_lt : (p.1 : ℕ) < (p.2 : ℕ) := (Finset.mem_filter.mp hp).2
        have hdiff : 1 ≤ ((p.2 : ℝ) - (p.1 : ℝ)) := by
          have : (1 : ℝ) ≤ ((p.2 : ℕ) - (p.1 : ℕ) : ℕ) :=
            by exact_mod_cast (by omega : 1 ≤ (p.2 : ℕ) - (p.1 : ℕ))
          rwa [Nat.cast_sub hp_lt.le] at this
        have hsum : 1 ≤ (p.1 : ℝ) + (p.2 : ℝ) + 2 := by
          linarith [show (0 : ℝ) ≤ p.1 from Nat.cast_nonneg _,
            show (0 : ℝ) ≤ p.2 from Nat.cast_nonneg _]
        have hsq : ∀ t : ℝ, 1 ≤ t → ∀ z : EuclideanSpace ℝ (Fin 1),
            (∀ j, z.ofLp j = c * t ∨ z.ofLp j = -(c * t)) → c ≤ ‖z‖ := fun t ht z hz ↦ by
          refine le_of_sq_le_sq ?_ (norm_nonneg _)
          rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton]
          rcases hz 0 with h | h <;> rw [h]
          · rw [mul_pow]; exact le_mul_of_one_le_right (sq_nonneg c) (by nlinarith)
          · rw [neg_sq, mul_pow]; exact le_mul_of_one_le_right (sq_nonneg c) (by nlinarith)
        exact le_min
          (hsq ((p.2 : ℝ) - (p.1 : ℝ)) hdiff (w p.1 - w p.2) fun _ ↦ Or.inr (by simp [w]; ring))
          (hsq ((p.1 : ℝ) + (p.2 : ℝ) + 2) hsum (w p.1 + w p.2) fun _ ↦ Or.inl (by simp [w]; ring))
      linarith
    have hsqrt_log : 1 ≤ Real.sqrt (Real.log (4 : ℝ)) := by simpa using Real.sqrt_le_sqrt hlog4
    have h16 : (1 / 16 : ℝ) ≤ c :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; linarith) hc_nn
    calc concreteDelta 1 4 = 1 / (32 * Real.sqrt (Real.log (4 : ℝ))) := by
          rw [concreteDelta_def, ite_eq_left (by omega : 2 ≤ 4)]; norm_num; ring
      _ ≤ 1 / (32 * 1) := by gcongr
      _ ≤ c / 2 := by linarith
      _ ≤ weightSep w := hsep_lb

/-- Concrete non-vacuity witness for `IsTypicalWeightMat C ctilde (concreteDelta 1)` for every
width `m` when `n = 4`, `d = 1`, `ctilde ≥ 1`, and `C ≥ max 3 (2 √ctilde)`. -/
theorem exists_isTypicalWeightMat (m : ℕ) {ctilde C : ℝ}
    (hct : 1 ≤ ctilde) (hC : max 3 (2 * Real.sqrt ctilde) ≤ C) :
    ∃ W : Fin m → Config 4 1, IsTypicalWeightMat C ctilde (concreteDelta 1) W := by
  obtain ⟨w, hw_typ, hw_sep⟩ := exists_isTypicalSingleWeight_and_sep_four_one hct hC
  exact ⟨fun _ ↦ w, fun _ ↦ hw_typ, ⟨Finset.univ, by simp; omega, fun _ _ ↦ hw_sep⟩⟩

/-- Asymptotic non-vacuity: for all sufficiently large `n` and every `m`, there exists
`W : Fin m → Config n d` satisfying `IsTypicalWeightMat C ctilde (concreteDelta d)`. -/
theorem eventually_exists_isTypicalWeightMat {d : ℕ} (hd : 0 < d) {ctilde C : ℝ}
    (hct : 0 < ctilde) (hC : Real.sqrt (2 * ctilde) < C) :
    ∀ᶠ n in atTop, ∀ m : ℕ, ∃ W : Fin m → Config n d,
      IsTypicalWeightMat C ctilde (concreteDelta d) W := by
  have htend := (tendsto_measureReal_not_isTypicalSingleWeight hd hct hC).add
    (tendsto_measureReal_not_isTypicalSep_concreteDelta hd hct)
  rw [add_zero] at htend
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with n hn_lt
  have hsingle : ∃ w : Config n d,
      IsTypicalSingleWeight C ctilde w ∧ IsTypicalSep (concreteDelta d) w := by
    by_contra hnone
    have hcov : Set.univ ⊆ {w : Config n d | ¬ IsTypicalSingleWeight C ctilde w} ∪
        {w : Config n d | ¬ IsTypicalSep (concreteDelta d) w} := fun w _ ↦ by
      by_contra hmem; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
      exact hnone ⟨w, hmem⟩
    have h1 : (1 : ℝ) = (xavierHeSingleWMeasure n d ctilde).real Set.univ := by simp
    have h2 := (measureReal_mono hcov (μ := xavierHeSingleWMeasure n d ctilde)).trans
      (measureReal_union_le _ _)
    linarith
  obtain ⟨w, hw_typ, hw_sep⟩ := hsingle
  exact fun m ↦ ⟨fun _ ↦ w, fun _ ↦ hw_typ, ⟨Finset.univ, by simp; omega, fun _ _ ↦ hw_sep⟩⟩

end Papers.arxiv_2205_12250

end
