module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Lucena, "Loss Functions for
   Classification using Structured Entropy", arXiv:2206.07122 (v1),
   https://arxiv.org/abs/2206.07122. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional KL Divergence, Cross-Entropy, and Empirical Log-Loss

Formalization of conditional Kullback–Leibler divergence, conditional cross-entropy, conditional
Gibbs duality, empirical marginal and conditional distributions, and the standard empirical
cross-entropy (log-loss) identity from Section 3.3 of Brian Lucena,
*"Loss Functions for Classification using Structured Entropy"* (`arXiv:2206.07122v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Support-inclusion KL bridges: `toMeasure_ac_of_support_subset`,
  `klDiv_toMeasure_eq_ofReal_discreteKLDiv`, `discreteKLDiv_toProbDist_nonneg`,
  `crossEntropyReal_inner_nonneg`.
- Joint kernel and conditional Shannon entropy, KL divergence, and cross-entropy:
  `jointKernel`, `jointKernel_apply`, `map_fst_jointKernel`, `condShannonEntropy`,
  `condEntropyReal_jointKernel`, `condEntropyRVReal_jointKernel`, `condKLDiv`,
  `condCrossEntropy`, `condKLDivReal`, `condCrossEntropyReal`,
  `condCrossEntropy_eq_add_condKLDiv`, `condShannonEntropy_le_condCrossEntropy`,
  `condKLDiv_eq_ofReal`, `condCrossEntropy_eq_ofReal`,
  `condKLDivReal_eq_condCrossEntropyReal_sub`, `condKLDivReal_nonneg`,
  `condShannonEntropy_le_condCrossEntropyReal`.
- Empirical distributions and standard log-loss:
  `empMarginal`, `empMarginal_apply`, `empMarginal_toReal_apply`, `mem_support_empMarginal_iff`,
  `empCond`, `empCond_apply_of_mem`, `empCond_toReal_apply_of_mem`, `emp_support_subset_iff`,
  `map_empCond`, `empCrossEntropy_eq_logLoss`, `empCrossEntropyReal_eq_logLoss`.

## Source correspondence

Corresponds to the first half of Section 3.3 of `arXiv:2206.07122v1`:
- Conditional KL objective and cross-entropy / conditional entropy identity: `jointKernel`,
  `condShannonEntropy`, `condEntropyReal_jointKernel`, `condKLDiv`, `condCrossEntropy`,
  `condKLDivReal`, `condCrossEntropyReal`, `condCrossEntropy_eq_add_condKLDiv`,
  `condKLDivReal_eq_condCrossEntropyReal_sub`, `condKLDivReal_nonneg`,
  `condShannonEntropy_le_condCrossEntropyReal`.
- Empirical distributions $P^e(X)$, $P^e(Y \mid X)$ and empirical log-loss identity:
  `empMarginal`, `empCond`, `empCrossEntropy_eq_logLoss`, `empCrossEntropyReal_eq_logLoss`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2206_07122

section SupportKLBridges

/-- Support inclusion between PMFs implies absolute continuity of their induced measures. -/
theorem toMeasure_ac_of_support_subset {α : Type*} [MeasurableSpace α]
    {p q : PMF α} (hsub : p.support ⊆ q.support) : p.toMeasure ≪ q.toMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_
  rw [p.toMeasure_apply hs]
  rw [q.toMeasure_apply hs, tsum_eq_zero_iff] at hqs
  refine tsum_eq_zero_iff.mpr fun a ↦ ?_
  by_cases has : a ∈ s
  · have hqa : q a = 0 := by simpa [has] using hqs a
    have hpa : p a = 0 := (p.apply_eq_zero_iff a).2 fun ha ↦ (q.apply_eq_zero_iff a).1 hqa (hsub ha)
    simp [has, hpa]
  · simp [has]

/-- Under support inclusion on a finite measurable space, extended KL divergence equals
`ENNReal.ofReal` of `discreteKLDiv`. -/
theorem klDiv_toMeasure_eq_ofReal_discreteKLDiv {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {p q : PMF α} (hsub : p.support ⊆ q.support) :
    klDiv p.toMeasure q.toMeasure = ENNReal.ofReal (discreteKLDiv p.toProbDist q.toProbDist) := by
  have hac := toMeasure_ac_of_support_subset hsub
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr p.toMeasure q.toMeasure) (μ := p.toMeasure) Integrable.of_finite,
    probReal_univ, probReal_univ, add_sub_cancel_right, discreteKLDiv_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [smul_eq_mul, PMF.toProbDist_apply]
  by_cases hpa : p a = 0
  · simp [Measure.real, p.toMeasure_apply_singleton a (measurableSet_singleton a), hpa]
  · have hqa : q a ≠ 0 := hsub ((p.mem_support_iff a).2 hpa)
    have hq_meas : q.toMeasure {a} ≠ 0 := by
      rwa [q.toMeasure_apply_singleton a (measurableSet_singleton a)]
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ a hq_meas (measure_ne_top _ _),
      Measure.real, Measure.real,
      p.toMeasure_apply_singleton a (measurableSet_singleton a),
      q.toMeasure_apply_singleton a (measurableSet_singleton a)]

/-- Under support inclusion, `discreteKLDiv` of the real probability vectors of two PMFs is
nonnegative. -/
theorem discreteKLDiv_toProbDist_nonneg {α : Type*} [Fintype α] {p q : PMF α}
    (hsub : p.support ⊆ q.support) :
    0 ≤ discreteKLDiv p.toProbDist q.toProbDist := by
  refine discreteKLDiv_nonneg p.toProbDist_nonneg q.toProbDist_nonneg
    p.sum_toReal_eq_one q.sum_toReal_eq_one fun a hqa ↦ ?_
  have hq0 : q a = 0 := ((ENNReal.toReal_eq_zero_iff (q a)).1 hqa).resolve_right (q.apply_ne_top a)
  have hp0 : p a = 0 := (p.apply_eq_zero_iff a).2 fun ha ↦ (q.apply_eq_zero_iff a).1 hq0 (hsub ha)
  simp [hp0]

/-- Real-valued cross-entropy sum `∑ y, -(p y).toReal * Real.log (q y).toReal` is nonnegative. -/
theorem crossEntropyReal_inner_nonneg {Y : Type*} [Fintype Y] (p q : PMF Y) :
    0 ≤ ∑ y : Y, -(p y).toReal * Real.log (q y).toReal := by
  refine Finset.sum_nonneg fun y _ ↦ ?_
  by_cases hqy : q y = 0
  · simp [hqy]
  · have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos hqy (q.apply_ne_top y)
    have hq_le : (q y).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one y)
    nlinarith [ENNReal.toReal_nonneg (a := p y), Real.log_nonpos hq_pos.le hq_le]

end SupportKLBridges

section ConditionalLoss

variable {X Y : Type*}

/-- Joint distribution on `X × Y` generated by a marginal `r : PMF X` and a conditional Markov
kernel `Pcond : X → PMF Y`. -/
def jointKernel (r : PMF X) (Pcond : X → PMF Y) : PMF (X × Y) :=
  r.bind fun x ↦ (Pcond x).map fun y ↦ (x, y)

/-- Definitional unfolding of `jointKernel`. -/
lemma jointKernel_def (r : PMF X) (Pcond : X → PMF Y) :
    jointKernel r Pcond = r.bind fun x ↦ (Pcond x).map fun y ↦ (x, y) := rfl

/-- Pointwise evaluation of `jointKernel r Pcond` at `(x, y)`. -/
@[simp, grind =]
theorem jointKernel_apply (r : PMF X) (Pcond : X → PMF Y) (x : X) (y : Y) :
    jointKernel r Pcond (x, y) = r x * Pcond x y := by
  classical
  rw [jointKernel_def, PMF.bind_apply, tsum_eq_single x]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'
      simp [hy'.symm]
  · intro x' hx'
    have h0 : ((Pcond x').map fun y' ↦ (x', y')) (x, y) = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.2 fun y' ↦ ?_
      have hne : (x, y) ≠ (x', y') := fun h ↦ hx' (congrArg Prod.fst h).symm
      simp [hne]
    rw [h0, mul_zero]

/-- Pointwise evaluation of `jointKernel r Pcond` at a pair `z : X × Y`. -/
theorem jointKernel_apply_prod (r : PMF X) (Pcond : X → PMF Y) (z : X × Y) :
    jointKernel r Pcond z = r z.1 * Pcond z.1 z.2 := by
  rcases z with ⟨x, y⟩
  exact jointKernel_apply r Pcond x y

/-- The first marginal of `jointKernel r Pcond` recovers `r`. -/
@[simp, grind =]
theorem map_fst_jointKernel (r : PMF X) (Pcond : X → PMF Y) :
    (jointKernel r Pcond).map Prod.fst = r := by
  rw [jointKernel_def, PMF.map_bind]
  have hconst : ∀ x : X, ((Pcond x).map fun y ↦ (x, y)).map Prod.fst = PMF.pure x := fun x ↦ by
    rw [PMF.map_comp]
    exact PMF.map_const (Pcond x) x
  simp_rw [hconst, PMF.bind_pure]

/-- Real-valued conditional Shannon entropy `H(Y | X) = ∑ x, (r x).toReal * H(Pcond x)` of a
marginal `r : PMF X` and conditional kernel `Pcond : X → PMF Y`. -/
def condShannonEntropy [Fintype X] [Fintype Y] (r : PMF X) (Pcond : X → PMF Y) : ℝ :=
  ∑ x : X, (r x).toReal * pmfShannonEntropyReal (Pcond x)

/-- Definitional unfolding of `condShannonEntropy`. -/
lemma condShannonEntropy_def [Fintype X] [Fintype Y] (r : PMF X) (Pcond : X → PMF Y) :
    condShannonEntropy r Pcond = ∑ x : X, (r x).toReal * pmfShannonEntropyReal (Pcond x) := rfl

/-- Conditional Shannon entropy `condShannonEntropy r Pcond` is nonnegative. -/
theorem condShannonEntropy_nonneg [Fintype X] [Fintype Y] (r : PMF X) (Pcond : X → PMF Y) :
    0 ≤ condShannonEntropy r Pcond := by
  rw [condShannonEntropy_def]
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _)

/-- Measure-level conditional Shannon entropy of the swapped joint kernel `(jointKernel r Pcond).map
Prod.swap` coincides with `condShannonEntropy r Pcond`. -/
theorem condEntropyReal_jointKernel [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (r : PMF X) (Pcond : X → PMF Y) :
    condEntropyReal ((jointKernel r Pcond).map Prod.swap).toMeasure =
      condShannonEntropy r Pcond := by
  classical
  let ρ : Measure (Y × X) := ((jointKernel r Pcond).map Prod.swap).toMeasure
  have hswap_apply : ∀ y x, ((jointKernel r Pcond).map Prod.swap) (y, x) = r x * Pcond x y :=
    fun y x ↦ by
      rw [PMF.map_apply, tsum_eq_single (x, y)]
      · simp
      · intro z hz
        have hne : (y, x) ≠ z.swap := fun h ↦ hz (by ext <;> [exact (congrArg Prod.snd h).symm;
          exact (congrArg Prod.fst h).symm])
        simp [hne]
  have hρ : ∀ y x, ρ.real {(y, x)} = (Pcond x y).toReal * (r x).toReal := fun y x ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      hswap_apply, ENNReal.toReal_mul, mul_comm]
  have hsnd_pmf : ((jointKernel r Pcond).map Prod.swap).map Prod.snd = r := by
    rw [PMF.map_comp, show Prod.snd ∘ (Prod.swap : X × Y → Y × X) = Prod.fst from rfl,
      map_fst_jointKernel]
  have hsnd : ∀ x, ρ.snd.real {x} = (r x).toReal := fun x ↦ by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, hsnd_pmf,
      Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [condEntropyReal_def, condShannonEntropy_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pmfShannonEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hρ y x, hsnd x]
  by_cases hrx : (r x).toReal = 0
  · simp [hrx]
  · by_cases hpxy : (Pcond x y).toReal = 0
    · simp [hpxy]
    · rw [show (r x).toReal / ((Pcond x y).toReal * (r x).toReal) = (Pcond x y).toReal⁻¹ by
          field_simp,
        Real.log_inv, Real.negMulLog]
      ring

/-- Random-variable conditional Shannon entropy `H(Y | X)` under `(jointKernel r Pcond).toMeasure`
equals `condShannonEntropy r Pcond`. -/
theorem condEntropyRVReal_jointKernel [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (r : PMF X) (Pcond : X → PMF Y) :
    condEntropyRVReal Prod.snd Prod.fst (jointKernel r Pcond).toMeasure =
      condShannonEntropy r Pcond := by
  rw [condEntropyRVReal_def, show (fun ω : X × Y ↦ (ω.2, ω.1)) = Prod.swap from rfl,
    PMF.toMeasure_map _ _ measurable_swap, condEntropyReal_jointKernel]

/-- Extended conditional Kullback–Leibler divergence `D(P(Y | X) ‖ Q(Y | X))` in `[0, ∞]`,
weighted by the marginal `r : PMF X`. -/
def condKLDiv [Fintype X] [MeasurableSpace Y]
    (r : PMF X) (Pcond Qcond : X → PMF Y) : ℝ≥0∞ :=
  ∑ x : X, r x * klDiv (Pcond x).toMeasure (Qcond x).toMeasure

/-- Definitional unfolding of `condKLDiv`. -/
lemma condKLDiv_def [Fintype X] [MeasurableSpace Y]
    (r : PMF X) (Pcond Qcond : X → PMF Y) :
    condKLDiv r Pcond Qcond =
      ∑ x : X, r x * klDiv (Pcond x).toMeasure (Qcond x).toMeasure := rfl

/-- Conditional KL divergence of a kernel against itself vanishes. -/
@[simp, grind =]
theorem condKLDiv_self [Fintype X] [MeasurableSpace Y]
    (r : PMF X) (Pcond : X → PMF Y) :
    condKLDiv r Pcond Pcond = 0 := by
  rw [condKLDiv_def]
  simp

/-- Extended conditional cross-entropy `H†(P(Y | X), Q(Y | X))` in `[0, ∞]`, weighted by `r`. -/
def condCrossEntropy [Fintype X] (r : PMF X) (Pcond Qcond : X → PMF Y) : ℝ≥0∞ :=
  ∑ x : X, r x * pmfCrossEntropy (Pcond x) (Qcond x)

/-- Definitional unfolding of `condCrossEntropy`. -/
lemma condCrossEntropy_def [Fintype X] (r : PMF X) (Pcond Qcond : X → PMF Y) :
    condCrossEntropy r Pcond Qcond =
      ∑ x : X, r x * pmfCrossEntropy (Pcond x) (Qcond x) := rfl

private lemma sum_mul_pmfShannonEntropy_eq_ofReal [Fintype X] [Fintype Y]
    (r : PMF X) (Pcond : X → PMF Y) :
    ∑ x : X, r x * pmfShannonEntropy (Pcond x) = ENNReal.ofReal (condShannonEntropy r Pcond) := by
  rw [condShannonEntropy_def, ENNReal.ofReal_sum_of_nonneg fun x _ ↦
    mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  conv_lhs => rw [← ENNReal.ofReal_toReal (r.apply_ne_top x)]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]

/-- At `Qcond = Pcond`, extended conditional cross-entropy equals `ENNReal.ofReal` of conditional
Shannon entropy. -/
@[simp, grind =]
theorem condCrossEntropy_self [Fintype X] [Fintype Y] (r : PMF X) (Pcond : X → PMF Y) :
    condCrossEntropy r Pcond Pcond = ENNReal.ofReal (condShannonEntropy r Pcond) := by
  rw [condCrossEntropy_def]
  simp_rw [pmfCrossEntropy_self]
  exact sum_mul_pmfShannonEntropy_eq_ofReal r Pcond

/-- Real-valued conditional Kullback–Leibler divergence `∑ x, (r x).toReal * D(Pcond x ‖ Qcond x)`.
-/
def condKLDivReal [Fintype X] [Fintype Y] (r : PMF X) (Pcond Qcond : X → PMF Y) : ℝ :=
  ∑ x : X, (r x).toReal * discreteKLDiv (Pcond x).toProbDist (Qcond x).toProbDist

/-- Definitional unfolding of `condKLDivReal`. -/
lemma condKLDivReal_def [Fintype X] [Fintype Y] (r : PMF X) (Pcond Qcond : X → PMF Y) :
    condKLDivReal r Pcond Qcond =
      ∑ x : X, (r x).toReal * discreteKLDiv (Pcond x).toProbDist (Qcond x).toProbDist := rfl

/-- Real-valued conditional KL divergence of a kernel against itself vanishes. -/
@[simp, grind =]
theorem condKLDivReal_self [Fintype X] [Fintype Y] (r : PMF X) (Pcond : X → PMF Y) :
    condKLDivReal r Pcond Pcond = 0 := by
  rw [condKLDivReal_def]
  simp

/-- Real-valued conditional cross-entropy
`∑ x, (r x).toReal * ∑ y, -(Pcond x y).toReal * log (Qcond x y).toReal`. -/
def condCrossEntropyReal [Fintype X] [Fintype Y] (r : PMF X) (Pcond Qcond : X → PMF Y) : ℝ :=
  ∑ x : X, (r x).toReal * ∑ y : Y, -(Pcond x y).toReal * Real.log (Qcond x y).toReal

/-- Definitional unfolding of `condCrossEntropyReal`. -/
lemma condCrossEntropyReal_def [Fintype X] [Fintype Y] (r : PMF X) (Pcond Qcond : X → PMF Y) :
    condCrossEntropyReal r Pcond Qcond =
      ∑ x : X, (r x).toReal * ∑ y : Y, -(Pcond x y).toReal * Real.log (Qcond x y).toReal := rfl

/-- Real-valued conditional cross-entropy of a kernel with itself equals conditional Shannon
entropy. -/
@[simp, grind =]
theorem condCrossEntropyReal_self [Fintype X] [Fintype Y] (r : PMF X) (Pcond : X → PMF Y) :
    condCrossEntropyReal r Pcond Pcond = condShannonEntropy r Pcond := by
  rw [condCrossEntropyReal_def, condShannonEntropy_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pmfShannonEntropyReal_def]
  congr 1

/-- **Unconditional conditional cross-entropy / KL identity** in `[0, ∞]`:
`H†(P(Y | X), Q(Y | X)) = H(Y | X) + D(P(Y | X) ‖ Q(Y | X))`. -/
theorem condCrossEntropy_eq_add_condKLDiv [Fintype X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (r : PMF X) (Pcond Qcond : X → PMF Y) :
    condCrossEntropy r Pcond Qcond =
      ENNReal.ofReal (condShannonEntropy r Pcond) + condKLDiv r Pcond Qcond := by
  rw [condCrossEntropy_def]
  simp_rw [pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv, mul_add, Finset.sum_add_distrib]
  rw [sum_mul_pmfShannonEntropy_eq_ofReal r Pcond, condKLDiv_def]

/-- **Conditional Gibbs inequality** in `[0, ∞]`: conditional Shannon entropy never exceeds
conditional cross-entropy. -/
theorem condShannonEntropy_le_condCrossEntropy [Fintype X] [Fintype Y]
    (r : PMF X) (Pcond Qcond : X → PMF Y) :
    ENNReal.ofReal (condShannonEntropy r Pcond) ≤ condCrossEntropy r Pcond Qcond := by
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [condCrossEntropy_eq_add_condKLDiv]
  exact le_self_add

/-- Under conditional support inclusion along `r.support`, extended conditional KL divergence
equals `ENNReal.ofReal` of `condKLDivReal`. -/
theorem condKLDiv_eq_ofReal [Fintype X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {r : PMF X} {Pcond Qcond : X → PMF Y}
    (hsupp : ∀ x ∈ r.support, (Pcond x).support ⊆ (Qcond x).support) :
    condKLDiv r Pcond Qcond = ENNReal.ofReal (condKLDivReal r Pcond Qcond) := by
  rw [condKLDiv_def, condKLDivReal_def]
  have hnn : ∀ x : X, 0 ≤ (r x).toReal *
      discreteKLDiv (Pcond x).toProbDist (Qcond x).toProbDist := fun x ↦ by
    by_cases hx : x ∈ r.support
    · exact mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_toProbDist_nonneg (hsupp x hx))
    · simp [(r.apply_eq_zero_iff x).2 hx]
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ r.support
  · rw [klDiv_toMeasure_eq_ofReal_discreteKLDiv (hsupp x hx)]
    conv_lhs => rw [← ENNReal.ofReal_toReal (r.apply_ne_top x)]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  · simp [(r.apply_eq_zero_iff x).2 hx]

/-- Under conditional support inclusion along `r.support`, extended conditional cross-entropy
equals `ENNReal.ofReal` of `condCrossEntropyReal`. -/
theorem condCrossEntropy_eq_ofReal [Fintype X] [Fintype Y]
    {r : PMF X} {Pcond Qcond : X → PMF Y}
    (hsupp : ∀ x ∈ r.support, (Pcond x).support ⊆ (Qcond x).support) :
    condCrossEntropy r Pcond Qcond = ENNReal.ofReal (condCrossEntropyReal r Pcond Qcond) := by
  rw [condCrossEntropy_def, condCrossEntropyReal_def,
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (crossEntropyReal_inner_nonneg (Pcond x) (Qcond x))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ r.support
  · rw [pmfCrossEntropy_fintype (hsupp x hx)]
    conv_lhs => rw [← ENNReal.ofReal_toReal (r.apply_ne_top x)]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  · simp [(r.apply_eq_zero_iff x).2 hx]

/-- **Real-valued conditional cross-entropy / KL identity** under conditional support inclusion
along `r.support`: `D(P(Y | X) ‖ Q(Y | X)) = H†(P(Y | X), Q(Y | X)) - H(Y | X)`. -/
theorem condKLDivReal_eq_condCrossEntropyReal_sub [Fintype X] [Fintype Y]
    {r : PMF X} {Pcond Qcond : X → PMF Y}
    (hsupp : ∀ x ∈ r.support, (Pcond x).support ⊆ (Qcond x).support) :
    condKLDivReal r Pcond Qcond =
      condCrossEntropyReal r Pcond Qcond - condShannonEntropy r Pcond := by
  rw [condKLDivReal_def, condCrossEntropyReal_def, condShannonEntropy_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ r.support
  · rw [← mul_sub, discreteKLDiv_eq_sum, pmfShannonEntropyReal_def, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [PMF.toProbDist_apply]
    by_cases hpy : Pcond x y = 0
    · simp [hpy]
    · have hqy : Qcond x y ≠ 0 := hsupp x hx ((Pcond x).mem_support_iff y |>.2 hpy)
      have hp_pos : 0 < (Pcond x y).toReal := ENNReal.toReal_pos hpy ((Pcond x).apply_ne_top y)
      have hq_pos : 0 < (Qcond x y).toReal := ENNReal.toReal_pos hqy ((Qcond x).apply_ne_top y)
      rw [Real.log_div hp_pos.ne' hq_pos.ne', Real.negMulLog]
      ring
  · simp [(r.apply_eq_zero_iff x).2 hx]

/-- Under conditional support inclusion along `r.support`, `condKLDivReal` is nonnegative. -/
theorem condKLDivReal_nonneg [Fintype X] [Fintype Y]
    {r : PMF X} {Pcond Qcond : X → PMF Y}
    (hsupp : ∀ x ∈ r.support, (Pcond x).support ⊆ (Qcond x).support) :
    0 ≤ condKLDivReal r Pcond Qcond := by
  rw [condKLDivReal_def]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  by_cases hx : x ∈ r.support
  · exact mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_toProbDist_nonneg (hsupp x hx))
  · simp [(r.apply_eq_zero_iff x).2 hx]

/-- **Real-valued conditional Gibbs inequality** under conditional support inclusion along
`r.support`: `condShannonEntropy r Pcond ≤ condCrossEntropyReal r Pcond Qcond`. -/
theorem condShannonEntropy_le_condCrossEntropyReal [Fintype X] [Fintype Y]
    {r : PMF X} {Pcond Qcond : X → PMF Y}
    (hsupp : ∀ x ∈ r.support, (Pcond x).support ⊆ (Qcond x).support) :
    condShannonEntropy r Pcond ≤ condCrossEntropyReal r Pcond Qcond := by
  linarith [condKLDivReal_eq_condCrossEntropyReal_sub hsupp, condKLDivReal_nonneg hsupp]

end ConditionalLoss

section EmpiricalLoss

variable {X Y : Type*}

/-- Normalization of the empirical marginal probability weights to sum to `1` in `[0, ∞]`. -/
lemma empMarginal_sum_eq_one [Fintype X] [DecidableEq X] {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) :
    ∑ i : X, ((Finset.univ.filter fun l ↦ x l = i).card : ℝ≥0∞) / (n : ℝ≥0∞) = 1 := by
  have hcard : ∑ i : X, (Finset.univ.filter fun l : Fin n ↦ x l = i).card = n := by
    have h := Finset.card_eq_sum_card_fiberwise (f := x) (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset X)) fun _ _ ↦ Finset.mem_univ _
    simpa using h.symm
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, hcard, ← div_eq_mul_inv]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)

/-- Empirical marginal distribution `P^e(X)` formed from `n > 0` observations `x : Fin n → X`. -/
def empMarginal [Fintype X] [DecidableEq X] {n : ℕ} (hn : 0 < n) (x : Fin n → X) : PMF X :=
  PMF.ofFintype (fun i ↦ ((Finset.univ.filter fun l ↦ x l = i).card : ℝ≥0∞) / (n : ℝ≥0∞))
    (empMarginal_sum_eq_one hn x)

/-- Definitional unfolding of `empMarginal`. -/
lemma empMarginal_def [Fintype X] [DecidableEq X] {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    empMarginal hn x =
      PMF.ofFintype (fun i ↦ ((Finset.univ.filter fun l ↦ x l = i).card : ℝ≥0∞) / (n : ℝ≥0∞))
        (empMarginal_sum_eq_one hn x) := rfl

/-- Pointwise mass of `empMarginal hn x` at `i : X`. -/
@[simp, grind =]
theorem empMarginal_apply [Fintype X] [DecidableEq X] {n : ℕ} (hn : 0 < n) (x : Fin n → X)
    (i : X) :
    empMarginal hn x i = ((Finset.univ.filter fun l ↦ x l = i).card : ℝ≥0∞) / (n : ℝ≥0∞) := rfl

/-- Real-valued pointwise mass of `empMarginal hn x` at `i : X`. -/
theorem empMarginal_toReal_apply [Fintype X] [DecidableEq X] {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (i : X) :
    (empMarginal hn x i).toReal = ((Finset.univ.filter fun l ↦ x l = i).card : ℝ) / (n : ℝ) := by
  rw [empMarginal_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Support characterization for `empMarginal`: `i` lies in the support iff `x l = i` for some
sample `l : Fin n`. -/
theorem mem_support_empMarginal_iff [Fintype X] [DecidableEq X] {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (i : X) :
    i ∈ (empMarginal hn x).support ↔ ∃ l : Fin n, x l = i := by
  rw [PMF.mem_support_iff, empMarginal_apply, ne_eq, ENNReal.div_eq_zero_iff,
    not_or, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [ENNReal.natCast_ne_top]

/-- Normalization of the empirical conditional weights at a nonempty fiber `x⁻¹({i})` to `1`
in `[0, ∞]`. -/
lemma empCond_sum_eq_one [DecidableEq X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (x : Fin n → X) (y : Fin n → Y) (i : X)
    (h : (Finset.univ.filter fun l ↦ x l = i).Nonempty) :
    ∑ j : Y, ((Finset.univ.filter fun l ↦ x l = i ∧ y l = j).card : ℝ≥0∞) /
      ((Finset.univ.filter fun l ↦ x l = i).card : ℝ≥0∞) = 1 := by
  have hcard : ∑ j : Y, (Finset.univ.filter fun l ↦ x l = i ∧ y l = j).card =
      (Finset.univ.filter fun l ↦ x l = i).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := y)
      (s := Finset.univ.filter fun l ↦ x l = i) (t := (Finset.univ : Finset Y))
      fun _ _ ↦ Finset.mem_univ _
    rw [hfib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    ext l
    simp
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, hcard, ← div_eq_mul_inv]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr h.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- Empirical conditional distribution `P^e(Y | X = i)` formed from `n > 0` paired observations
`(x, y)`, defaulting to `PMF.pure (y ⟨0, hn⟩)` when `i` does not occur among `x`. -/
def empCond [DecidableEq X] [Fintype Y] [DecidableEq Y] {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (y : Fin n → Y) (i : X) : PMF Y :=
  if h : (Finset.univ.filter fun l ↦ x l = i).Nonempty then
    PMF.ofFintype (fun j ↦ ((Finset.univ.filter fun l ↦ x l = i ∧ y l = j).card : ℝ≥0∞) /
      ((Finset.univ.filter fun l ↦ x l = i).card : ℝ≥0∞)) (empCond_sum_eq_one x y i h)
  else
    PMF.pure (y ⟨0, hn⟩)

/-- Definitional unfolding of `empCond`. -/
lemma empCond_def [DecidableEq X] [Fintype Y] [DecidableEq Y] {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (y : Fin n → Y) (i : X) :
    empCond hn x y i =
      if h : (Finset.univ.filter fun l ↦ x l = i).Nonempty then
        PMF.ofFintype (fun j ↦ ((Finset.univ.filter fun l ↦ x l = i ∧ y l = j).card : ℝ≥0∞) /
          ((Finset.univ.filter fun l ↦ x l = i).card : ℝ≥0∞)) (empCond_sum_eq_one x y i h)
      else
        PMF.pure (y ⟨0, hn⟩) := rfl

/-- Pointwise empirical conditional probability when `i` occurs among `x`. -/
theorem empCond_apply_of_exists [DecidableEq X] [Fintype Y] [DecidableEq Y] {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (y : Fin n → Y) {i : X} (hi : ∃ l : Fin n, x l = i) (j : Y) :
    empCond hn x y i j =
      ((Finset.univ.filter fun l ↦ x l = i ∧ y l = j).card : ℝ≥0∞) /
        ((Finset.univ.filter fun l ↦ x l = i).card : ℝ≥0∞) := by
  have hne : (Finset.univ.filter fun l ↦ x l = i).Nonempty := by
    obtain ⟨l, hl⟩ := hi
    exact ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩⟩
  rw [empCond_def]
  split_ifs
  rfl

/-- Pointwise empirical conditional probability at `i ∈ (empMarginal hn x).support`. -/
theorem empCond_apply_of_mem [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (hn : 0 < n) (x : Fin n → X) (y : Fin n → Y) {i : X}
    (hi : i ∈ (empMarginal hn x).support) (j : Y) :
    empCond hn x y i j =
      ((Finset.univ.filter fun l ↦ x l = i ∧ y l = j).card : ℝ≥0∞) /
        ((Finset.univ.filter fun l ↦ x l = i).card : ℝ≥0∞) :=
  empCond_apply_of_exists hn x y ((mem_support_empMarginal_iff hn x i).1 hi) j

/-- Real-valued empirical conditional probability when `i` occurs among `x`. -/
theorem empCond_toReal_apply_of_exists [DecidableEq X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (hn : 0 < n) (x : Fin n → X) (y : Fin n → Y) {i : X} (hi : ∃ l : Fin n, x l = i) (j : Y) :
    (empCond hn x y i j).toReal =
      ((Finset.univ.filter fun l ↦ x l = i ∧ y l = j).card : ℝ) /
        ((Finset.univ.filter fun l ↦ x l = i).card : ℝ) := by
  rw [empCond_apply_of_exists hn x y hi j, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- Real-valued empirical conditional probability at `i ∈ (empMarginal hn x).support`. -/
theorem empCond_toReal_apply_of_mem [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (y : Fin n → Y) {i : X}
    (hi : i ∈ (empMarginal hn x).support) (j : Y) :
    (empCond hn x y i j).toReal =
      ((Finset.univ.filter fun l ↦ x l = i ∧ y l = j).card : ℝ) /
        ((Finset.univ.filter fun l ↦ x l = i).card : ℝ) :=
  empCond_toReal_apply_of_exists hn x y ((mem_support_empMarginal_iff hn x i).1 hi) j

/-- Pointwise evaluation of `empCond` outside the empirical marginal support. -/
theorem empCond_apply_of_notMem [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (hn : 0 < n) (x : Fin n → X) (y : Fin n → Y) {i : X}
    (hi : i ∉ (empMarginal hn x).support) :
    empCond hn x y i = PMF.pure (y ⟨0, hn⟩) := by
  have hne : ¬ (Finset.univ.filter fun l ↦ x l = i).Nonempty := by
    rintro ⟨l, hl⟩
    exact hi ((mem_support_empMarginal_iff hn x i).2 ⟨l, (Finset.mem_filter.1 hl).2⟩)
  rw [empCond_def]
  split_ifs
  rfl

/-- Support characterization for `empCond` at `i ∈ (empMarginal hn x).support`. -/
theorem mem_support_empCond_iff_of_mem [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (y : Fin n → Y) {i : X}
    (hi : i ∈ (empMarginal hn x).support) (j : Y) :
    j ∈ (empCond hn x y i).support ↔ ∃ l : Fin n, x l = i ∧ y l = j := by
  rw [PMF.mem_support_iff, empCond_apply_of_mem hn x y hi j, ne_eq, ENNReal.div_eq_zero_iff,
    not_or, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [ENNReal.natCast_ne_top]

/-- Empirical conditional support inclusion across `empMarginal` is equivalent to positivity of
`Qcond` on every observed pair `(x l, y l)`. -/
theorem emp_support_subset_iff [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (hn : 0 < n) (x : Fin n → X) (y : Fin n → Y) (Qcond : X → PMF Y) :
    (∀ i ∈ (empMarginal hn x).support, (empCond hn x y i).support ⊆ (Qcond i).support) ↔
      ∀ l : Fin n, Qcond (x l) (y l) ≠ 0 := by
  refine ⟨fun h l ↦ ?_, fun h i hi j hj ↦ ?_⟩
  · have hxi : x l ∈ (empMarginal hn x).support :=
      (mem_support_empMarginal_iff hn x (x l)).2 ⟨l, rfl⟩
    have hyl : y l ∈ (empCond hn x y (x l)).support :=
      (mem_support_empCond_iff_of_mem hn x y hxi (y l)).2 ⟨l, rfl, rfl⟩
    exact ((Qcond (x l)).mem_support_iff (y l)).1 (h (x l) hxi hyl)
  · obtain ⟨l, hxl, hyl⟩ := (mem_support_empCond_iff_of_mem hn x y hi j).1 hj
    rw [PMF.mem_support_iff, ← hxl, ← hyl]
    exact h l

/-- Pushing forward the empirical conditional distribution `empCond hn x y i` along a coarsening
map `f : Y → Z` produces the empirical conditional distribution of `(x, f ∘ y)`. -/
theorem map_empCond {Z : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] {n : ℕ} (hn : 0 < n) (x : Fin n → X) (y : Fin n → Y)
    (f : Y → Z) (i : X) :
    (empCond hn x y i).map f = empCond hn x (f ∘ y) i := by
  ext z
  by_cases hi : ∃ l : Fin n, x l = i
  · rw [PMF.map_apply, tsum_fintype, empCond_apply_of_exists hn x (f ∘ y) hi z]
    have hfib : (Finset.univ.filter fun l ↦ x l = i ∧ (f ∘ y) l = z).card =
        ∑ j ∈ (Finset.univ : Finset Y),
          (Finset.univ.filter fun l ↦ x l = i ∧ y l = j ∧ f j = z).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := y) (t := (Finset.univ : Finset Y))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, true_and]
      constructor
      · rintro ⟨⟨hxl, hf⟩, rfl⟩
        exact ⟨hxl, rfl, hf⟩
      · rintro ⟨hxl, rfl, hf⟩
        exact ⟨⟨hxl, hf⟩, rfl⟩
    rw [hfib, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hz
    · rw [empCond_apply_of_exists hn x y hi j, div_eq_mul_inv]
      congr 3
      ext l
      simp [hz]
    · have hemp : (Finset.univ.filter fun l ↦ x l = i ∧ y l = j ∧ f j = z) = ∅ := by
        ext l
        simp [Ne.symm hz]
      rw [hemp]
      simp
  · have hne : ¬ (Finset.univ.filter fun l ↦ x l = i).Nonempty := by
      rintro ⟨l, hl⟩
      exact hi ⟨l, (Finset.mem_filter.1 hl).2⟩
    have h1 : empCond hn x y i = PMF.pure (y ⟨0, hn⟩) := by
      rw [empCond_def, dite_eq_right hne]
    have h2 : empCond hn x (f ∘ y) i = PMF.pure ((f ∘ y) ⟨0, hn⟩) := by
      rw [empCond_def, dite_eq_right hne]
    rw [h1, h2, PMF.pure_map]
    rfl

/-- **Empirical cross-entropy equals log-loss** in `[0, ∞]`:
`H†(P^e(Y | X), Q(Y | X)) = n⁻¹ * ∑ l, (-log Q(y_l | x_l)).toENNReal`. -/
theorem empCrossEntropy_eq_logLoss [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (y : Fin n → Y) (Qcond : X → PMF Y) :
    condCrossEntropy (empMarginal hn x) (empCond hn x y) Qcond =
      (n : ℝ≥0∞)⁻¹ * ∑ l : Fin n, (-ENNReal.log (Qcond (x l) (y l))).toENNReal := by
  rw [condCrossEntropy_def]
  have hterm : ∀ i : X,
      empMarginal hn x i * pmfCrossEntropy (empCond hn x y i) (Qcond i) =
        (n : ℝ≥0∞)⁻¹ * ∑ l with x l = i, (-ENNReal.log (Qcond (x l) (y l))).toENNReal :=
    fun i ↦ by
      by_cases hi : i ∈ (empMarginal hn x).support
      · have hne : (Finset.univ.filter fun l ↦ x l = i).Nonempty := by
          obtain ⟨l, hl⟩ := (mem_support_empMarginal_iff hn x i).1 hi
          exact ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩⟩
        have hc0 : ((Finset.univ.filter fun l ↦ x l = i).card : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.mpr hne.card_pos.ne'
        have hctop : ((Finset.univ.filter fun l ↦ x l = i).card : ℝ≥0∞) ≠ ∞ :=
          ENNReal.natCast_ne_top _
        rw [pmfCrossEntropy_def, tsum_fintype, Finset.mul_sum]
        have hinner : ∀ j : Y,
            empMarginal hn x i *
                (empCond hn x y i j * (-ENNReal.log (Qcond i j)).toENNReal) =
              (n : ℝ≥0∞)⁻¹ *
                ∑ l with x l = i ∧ y l = j, (-ENNReal.log (Qcond (x l) (y l))).toENNReal :=
          fun j ↦ by
            rw [empMarginal_apply, empCond_apply_of_mem hn x y hi j]
            have hmul :
                (((Finset.univ.filter fun l ↦ x l = i).card : ℝ≥0∞) / (n : ℝ≥0∞)) *
                    (((Finset.univ.filter fun l ↦ x l = i ∧ y l = j).card : ℝ≥0∞) /
                      ((Finset.univ.filter fun l ↦ x l = i).card : ℝ≥0∞)) =
                  (n : ℝ≥0∞)⁻¹ *
                    ((Finset.univ.filter fun l ↦ x l = i ∧ y l = j).card : ℝ≥0∞) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              calc
                (↑(Finset.univ.filter fun l ↦ x l = i).card * (n : ℝ≥0∞)⁻¹) *
                    (↑(Finset.univ.filter fun l ↦ x l = i ∧ y l = j).card *
                      (↑(Finset.univ.filter fun l ↦ x l = i).card)⁻¹)
                  = (n : ℝ≥0∞)⁻¹ *
                      ((↑(Finset.univ.filter fun l ↦ x l = i).card *
                        (↑(Finset.univ.filter fun l ↦ x l = i).card)⁻¹) *
                        ↑(Finset.univ.filter fun l ↦ x l = i ∧ y l = j).card) := by ring
                _ = (n : ℝ≥0∞)⁻¹ *
                      ↑(Finset.univ.filter fun l ↦ x l = i ∧ y l = j).card := by
                    rw [ENNReal.mul_inv_cancel hc0 hctop, one_mul]
            rw [← mul_assoc, hmul, mul_assoc]
            congr 1
            have hcon :
                ∑ l with x l = i ∧ y l = j, (-ENNReal.log (Qcond (x l) (y l))).toENNReal =
                  ∑ l with x l = i ∧ y l = j, (-ENNReal.log (Qcond i j)).toENNReal :=
              Finset.sum_congr rfl fun l hl ↦ by
                obtain ⟨hxl, hyl⟩ := (Finset.mem_filter.1 hl).2
                rw [hxl, hyl]
            rw [hcon, Finset.sum_const, nsmul_eq_mul]
        simp_rw [hinner, ← Finset.mul_sum]
        congr 1
        have hfib := Finset.sum_fiberwise_of_maps_to (g := y)
          (s := Finset.univ.filter fun l ↦ x l = i) (t := (Finset.univ : Finset Y))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun l ↦ (-ENNReal.log (Qcond (x l) (y l))).toENNReal)
        rw [← hfib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        ext l
        simp
      · have h0 : empMarginal hn x i = 0 := (empMarginal hn x).apply_eq_zero_iff i |>.2 hi
        have hemp : (Finset.univ.filter fun l ↦ x l = i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro l _ hxl
          exact hi ((mem_support_empMarginal_iff hn x i).2 ⟨l, hxl⟩)
        simp [h0, hemp]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_fiberwise_of_maps_to (g := x) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _) (fun l ↦ (-ENNReal.log (Qcond (x l) (y l))).toENNReal)

/-- **Real-valued empirical cross-entropy equals log-loss**: when `Qcond (x l) (y l) ≠ 0` for all
samples `l : Fin n`, `H†(P^e(Y | X), Q(Y | X)) = -n⁻¹ * ∑ l, log (Q(y_l | x_l))`. -/
theorem empCrossEntropyReal_eq_logLoss [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (y : Fin n → Y) (Qcond : X → PMF Y)
    (hQ : ∀ l : Fin n, Qcond (x l) (y l) ≠ 0) :
    condCrossEntropyReal (empMarginal hn x) (empCond hn x y) Qcond =
      - (n : ℝ)⁻¹ * ∑ l : Fin n, Real.log (Qcond (x l) (y l)).toReal := by
  have hsupp : ∀ i ∈ (empMarginal hn x).support,
      (empCond hn x y i).support ⊆ (Qcond i).support :=
    (emp_support_subset_iff hn x y Qcond).2 hQ
  have hce : condCrossEntropy (empMarginal hn x) (empCond hn x y) Qcond =
      ENNReal.ofReal (condCrossEntropyReal (empMarginal hn x) (empCond hn x y) Qcond) :=
    condCrossEntropy_eq_ofReal hsupp
  have hlog_nn : ∀ l : Fin n, 0 ≤ -Real.log (Qcond (x l) (y l)).toReal := fun l ↦ by
    have hpos : 0 < (Qcond (x l) (y l)).toReal :=
      ENNReal.toReal_pos (hQ l) ((Qcond (x l)).apply_ne_top (y l))
    have hle : (Qcond (x l) (y l)).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top ((Qcond (x l)).coe_le_one (y l))
    linarith [Real.log_nonpos hpos.le hle]
  have hrhs_enn :
      (n : ℝ≥0∞)⁻¹ * ∑ l : Fin n, (-ENNReal.log (Qcond (x l) (y l))).toENNReal =
        ENNReal.ofReal (- (n : ℝ)⁻¹ * ∑ l : Fin n, Real.log (Qcond (x l) (y l)).toReal) := by
    have hterm : ∀ l : Fin n,
        (-ENNReal.log (Qcond (x l) (y l))).toENNReal =
          ENNReal.ofReal (-Real.log (Qcond (x l) (y l)).toReal) := fun l ↦ by
      rw [ENNReal.log_pos_real (hQ l) ((Qcond (x l)).apply_ne_top (y l)),
        ← EReal.coe_neg, EReal.real_coe_toENNReal]
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun l _ ↦ hlog_nn l]
    rw [show (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n : ℝ)⁻¹) by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn)],
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n))]
    congr 1
    rw [Finset.sum_neg_distrib]
    ring
  have heq := hce.symm.trans ((empCrossEntropy_eq_logLoss hn x y Qcond).trans hrhs_enn)
  have hlhs_nn : 0 ≤ condCrossEntropyReal (empMarginal hn x) (empCond hn x y) Qcond := by
    rw [condCrossEntropyReal_def]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg ENNReal.toReal_nonneg (crossEntropyReal_inner_nonneg _ _)
  have hrhs_nn : 0 ≤ - (n : ℝ)⁻¹ * ∑ l : Fin n, Real.log (Qcond (x l) (y l)).toReal := by
    rw [show - (n : ℝ)⁻¹ * ∑ l : Fin n, Real.log (Qcond (x l) (y l)).toReal =
        (n : ℝ)⁻¹ * ∑ l : Fin n, -Real.log (Qcond (x l) (y l)).toReal by
      rw [Finset.sum_neg_distrib]; ring]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun l _ ↦ hlog_nn l)
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).1 heq

end EmpiricalLoss

end Papers.arxiv_2206_07122

end
