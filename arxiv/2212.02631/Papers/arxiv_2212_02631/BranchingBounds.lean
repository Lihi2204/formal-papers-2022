module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su-Chan Park, Joachim Krug, Léo Touzo,
   Peter Mörters, "Branching with selection and mutation I: Mutant fitness of Fr\'echet type",
   arXiv:2212.02631, https://arxiv.org/abs/2212.02631, DOI:
   https://doi.org/10.1007/s10955-023-03125-3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import PaperLib.Probability.MarkovChain.Inhomogeneous
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Poisson Kernels, Markov Prefix-Shift Conditioning, and Galton–Watson Bounds

Formalizes the Poisson Markov/thinning infrastructure, inhomogeneous and homogeneous Markov
prefix-shift conditioning bounds, and the two Galton–Watson estimates (`Th:galton` / `Eq:GL` and
`Th:tdG`) from `arXiv:2212.02631` (`fre_arxiv.tex`) under standard Lean axioms.

## Main declarations

- **Poisson kernel, moments, and thinning**: `poissonKernel`, `measurable_poissonMeasure`,
  `convolutionPower_poissonMeasure`, `hasFiniteOffspringMean_poissonMeasure`,
  `offspringMean_poissonMeasure`, `integrable_sq_poissonMeasure`,
  `integral_sub_mean_sq_poissonMeasure`, `bernoulliThinning_poissonMeasure`,
  `partitionThinning_poissonMeasure`.
- **Markov prefix-shift and future conditioning**: `shiftPath`,
  `traj_inhomMarkovStep_map_shiftPath`, `inhomMarkovChainLaw_prefix_inter_shift`,
  `inhomMarkovChainLaw_real_prefix_inter_shift_le`, `markovChainLaw_prefix_inter_shift`,
  `markovChainLaw_real_prefix_inter_shift_le`.
- **Galton–Watson step kernel and bounds**: `gwStepKernel`,
  `markovChainLaw_gwStepKernel_map_eval`, `offspringMean_gwDescendantMeasure_poisson`,
  `variance_gwDescendantMeasure_poisson`, `galton_single_step_prob_le`,
  `poisson_gw_lower_bound`, `gwTreeMeasure_poisson_lower_bound`,
  `markovChainLaw_poisson_gw_lower_bound`, `tdG_bound_of_integral_le`,
  `inhomGW_tdG_bound_of_hasLaw`, `inhomGW_tdG_bound`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2212_02631

/-! ### 1. Poisson Kernel, Moments, Convolution Powers, and Thinning -/

section PoissonTools

/-- Measurability of the Poisson measure family `r ↦ poissonMeasure r` on `ℝ≥0`. -/
theorem measurable_poissonMeasure : Measurable (fun r : ℝ≥0 ↦ poissonMeasure r) := by
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have hterm : ∀ n : ℕ, Measurable fun r : ℝ≥0 ↦
      (ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) •
        Measure.dirac n) s := by
    intro n
    have hcoeff : Measurable fun r : ℝ≥0 ↦
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
      fun_prop
    by_cases hn : n ∈ s
    · simpa [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, hn] using hcoeff
    · simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hn]
  have hsum : (fun r : ℝ≥0 ↦ poissonMeasure r s) = fun r : ℝ≥0 ↦
      ∑' n : ℕ,
        (ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) •
          Measure.dirac n) s := by
    funext r
    rw [poissonMeasure, Measure.sum_apply _ MeasurableSet.of_discrete]
  rw [hsum]
  exact Measurable.tsum hterm

/-- The Markov kernel mapping a nonnegative real rate `r : ℝ≥0` to `poissonMeasure r`. -/
def poissonKernel : Kernel ℝ≥0 ℕ where
  toFun := poissonMeasure
  measurable' := measurable_poissonMeasure

/-- Definitional unfolding of `poissonKernel`. -/
theorem poissonKernel_def :
    poissonKernel = ⟨poissonMeasure, measurable_poissonMeasure⟩ := by
  rfl

/-- Pointwise evaluation of `poissonKernel` at rate `r : ℝ≥0`. -/
@[simp, grind =]
theorem poissonKernel_apply (r : ℝ≥0) : poissonKernel r = poissonMeasure r := by
  rfl

/-- `poissonKernel` is a Markov kernel. -/
instance instIsMarkovKernelPoissonKernel : IsMarkovKernel poissonKernel :=
  ⟨fun _ ↦ by rw [poissonKernel_apply]; infer_instance⟩

/-- The `k`-fold additive convolution power of `poissonMeasure r` is `poissonMeasure (k * r)`. -/
theorem convolutionPower_poissonMeasure (r : ℝ≥0) (k : ℕ) :
    (poissonMeasure r).convolutionPower k = poissonMeasure ((k : ℝ≥0) * r) := by
  induction k with
  | zero =>
    simp [Measure.convolutionPower_zero, TauCeti.Probability.poissonMeasure_zero]
  | succ k ih =>
    rw [Measure.convolutionPower_succ, ih, poissonMeasure_conv_poissonMeasure, Nat.cast_succ,
      add_mul, one_mul]

/-- Every Poisson measure has finite offspring mean. -/
theorem hasFiniteOffspringMean_poissonMeasure (r : ℝ≥0) :
    HasFiniteOffspringMean (poissonMeasure r) where
  toIsProbabilityMeasure := inferInstance
  integrable_natCast := by
    simpa only [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one

scoped instance instHasFiniteOffspringMeanPoissonMeasure (r : ℝ≥0) :
    HasFiniteOffspringMean (poissonMeasure r) :=
  hasFiniteOffspringMean_poissonMeasure r

/-- The offspring mean of `poissonMeasure r` equals its rate `r`. -/
theorem offspringMean_poissonMeasure (r : ℝ≥0) :
    offspringMean (poissonMeasure r) = (r : ℝ) := by
  rw [offspringMean_def, TauCeti.Probability.integral_natCast_poissonMeasure]

/-- The square of the count is integrable under `poissonMeasure r`. -/
theorem integrable_sq_poissonMeasure (r : ℝ≥0) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (poissonMeasure r) := by
  simpa only [Real.rpow_two] using
    TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 2) (by norm_num)

/-- The centered second moment of `poissonMeasure r` equals `r`. -/
theorem integral_sub_mean_sq_poissonMeasure (r : ℝ≥0) :
    ∫ k : ℕ, ((k : ℝ) - (r : ℝ)) ^ 2 ∂poissonMeasure r = (r : ℝ) := by
  have hvar := TauCeti.Probability.variance_natCast_poissonMeasure r
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable,
    TauCeti.Probability.integral_natCast_poissonMeasure] at hvar
  exact hvar

private def boolCategoricalSimplex (p : unitInterval) : Convexity.StdSimplex ℝ≥0 Bool where
  weights := Finsupp.equivFunOnFinite.symm fun b ↦
    if b then unitInterval.toNNReal p else unitInterval.toNNReal (σ p)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp

private lemma categoricalMeasure_boolCategoricalSimplex (p : unitInterval) :
    TauCeti.Probability.categoricalMeasure (boolCategoricalSimplex p) =
      bernoulliMeasure true false p := by
  rw [TauCeti.Probability.categoricalMeasure_def, Fintype.sum_bool, bernoulliMeasure_def]
  have htrue : (boolCategoricalSimplex p).weights true = unitInterval.toNNReal p := by
    simp [boolCategoricalSimplex]
  have hfalse : (boolCategoricalSimplex p).weights false = unitInterval.toNNReal (σ p) := by
    simp [boolCategoricalSimplex]
  rw [htrue, hfalse]
  rfl

private lemma map_prod_pi_bool {α : Type*} [MeasurableSpace α] (μ : Bool → Measure α)
    [∀ b, IsProbabilityMeasure (μ b)] :
    (Measure.pi μ).map (fun g : Bool → α ↦ (g false, g true)) = (μ false).prod (μ true) := by
  refine (Measure.ext_prod fun {s} {t} hs ht ↦ ?_).symm
  have hm : Measurable (fun g : Bool → α ↦ (g false, g true)) :=
    (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  rw [Measure.map_apply hm (hs.prod ht), Measure.prod_prod]
  have hpre : (fun g : Bool → α ↦ (g false, g true)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi (fun b ↦ match b with | false => s | true => t) := by
    ext g
    simp
  have hmeas : ∀ b ∈ (Set.univ : Set Bool),
      MeasurableSet (match b with | false => s | true => t) := by
    intro b _
    cases b <;> assumption
  rw [hpre, Measure.pi_pi, Fintype.prod_bool, mul_comm]

private lemma measurable_card_filter_comp {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι] (f : α → ι) (hf : Measurable f) (i : ι) :
    Measurable fun z : ℕ × (ℕ → α) ↦ ((Finset.range z.1).filter fun j ↦ f (z.2 j) = i).card := by
  refine measurable_from_prod_countable_right fun k ↦ ?_
  have hsum : (fun x : ℕ → α ↦ ((Finset.range k).filter fun j ↦ f (x j) = i).card) =
      fun x : ℕ → α ↦ ∑ j ∈ Finset.range k, if f (x j) = i then (1 : ℕ) else 0 := by
    funext x
    rw [Finset.card_filter]
  rw [hsum]
  refine Finset.measurable_sum (Finset.range k) fun j _ ↦ ?_
  have hind : (fun b : ι ↦ if b = i then (1 : ℕ) else 0) =
      Set.indicator {i} (fun _ ↦ (1 : ℕ)) := by
    ext b
    simp [Set.indicator]
  have hm_ind : Measurable (fun b : ι ↦ if b = i then (1 : ℕ) else 0) := by
    rw [hind]
    exact measurable_const.indicator (measurableSet_singleton i)
  exact hm_ind.comp (hf.comp (measurable_pi_apply j))

/-- Independent Bernoulli thinning of a Poisson number of trials produces two independent Poisson
counts with rates `(1 - p) * r` and `p * r`. -/
theorem bernoulliThinning_poissonMeasure (r : ℝ≥0) (p : unitInterval) :
    ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p)).map
        (fun z : ℕ × (ℕ → Bool) ↦
          (((Finset.range z.1).filter fun j ↦ z.2 j = false).card,
           ((Finset.range z.1).filter fun j ↦ z.2 j = true).card)) =
      (poissonMeasure ((1 - unitInterval.toNNReal p) * r)).prod
        (poissonMeasure (unitInterval.toNNReal p * r)) := by
  have hcat := categoricalMeasure_boolCategoricalSimplex p
  have hmult :=
    TauCeti.Probability.map_card_filter_prod_poissonMeasure r (boolCategoricalSimplex p)
  have hmap_eval : Measurable (fun g : Bool → ℕ ↦ (g false, g true)) :=
    (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  have hcount : Measurable (fun z : ℕ × (ℕ → Bool) ↦
      fun i : Bool ↦ ((Finset.range z.1).filter fun j ↦ z.2 j = i).card) :=
    measurable_pi_iff.mpr fun i ↦ measurable_card_filter_comp id measurable_id i
  have hcomp := congrArg (Measure.map fun g : Bool → ℕ ↦ (g false, g true)) hmult
  rw [Measure.map_map hmap_eval hcount, hcat] at hcomp
  have hpi : (Measure.pi fun i : Bool ↦
      poissonMeasure (r * (boolCategoricalSimplex p).weights i)).map
      (fun g : Bool → ℕ ↦ (g false, g true)) =
      (poissonMeasure ((1 - unitInterval.toNNReal p) * r)).prod
        (poissonMeasure (unitInterval.toNNReal p * r)) := by
    rw [map_prod_pi_bool]
    have hfalse : r * (boolCategoricalSimplex p).weights false =
        (1 - unitInterval.toNNReal p) * r := by
      have hs : unitInterval.toNNReal (σ p) = 1 - unitInterval.toNNReal p :=
        (tsub_eq_of_eq_add (unitInterval.toNNReal_symm_add_toNNReal p).symm).symm
      simp [boolCategoricalSimplex, hs, mul_comm]
    have htrue : r * (boolCategoricalSimplex p).weights true = unitInterval.toNNReal p * r := by
      simp [boolCategoricalSimplex, mul_comm]
    rw [hfalse, htrue]
  simpa only [Function.comp_def] using hcomp.trans hpi

private noncomputable def pushforwardSimplex {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ι) (hf : Measurable f) :
    Convexity.StdSimplex ℝ≥0 ι where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦
    (⟨μ.real (f ⁻¹' {i}), measureReal_nonneg⟩ : ℝ≥0)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_one]
    have hprob : IsProbabilityMeasure (μ.map f) :=
      ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hsum := sum_measureReal_singleton (μ := μ.map f) Finset.univ
    have huniv : ((Finset.univ : Finset ι) : Set ι) = Set.univ := Finset.coe_univ
    rw [huniv, probReal_univ] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change μ.real (f ⁻¹' {i}) = (μ.map f).real {i}
    rw [map_measureReal_apply hf (measurableSet_singleton i)]

private lemma categoricalMeasure_pushforwardSimplex {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ι) (hf : Measurable f) :
    TauCeti.Probability.categoricalMeasure (pushforwardSimplex μ f hf) = μ.map f := by
  have hprob : IsProbabilityMeasure (μ.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [TauCeti.Probability.categoricalMeasure_singleton]
  have hw : ((pushforwardSimplex μ f hf).weights i : ℝ≥0∞) =
      ENNReal.ofReal (μ.real (f ⁻¹' {i})) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hw, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _),
    Measure.map_apply hf (measurableSet_singleton i)]

/-- Independent multinomial thinning of a Poisson number of i.i.d. draws along a measurable
finite partition `f : α → ι` produces independent Poisson counts with rates
`r * μ.real (f ⁻¹' {i})`. -/
theorem partitionThinning_poissonMeasure {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (r : ℝ≥0) (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ι) (hf : Measurable f) :
    ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ μ)).map
        (fun z : ℕ × (ℕ → α) ↦ fun i : ι ↦
          ((Finset.range z.1).filter fun j ↦ f (z.2 j) = i).card) =
      Measure.pi (fun i : ι ↦ poissonMeasure (r * ⟨μ.real (f ⁻¹' {i}), measureReal_nonneg⟩)) := by
  have hcat := categoricalMeasure_pushforwardSimplex μ f hf
  have hfpi : Measurable (fun (x : ℕ → α) (j : ℕ) ↦ f (x j)) :=
    measurable_pi_iff.mpr fun j ↦ hf.comp (measurable_pi_apply j)
  have hprod : ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ μ)).map
      (Prod.map id (fun x j ↦ f (x j))) =
      (poissonMeasure r).prod
        (Measure.infinitePi fun _ : ℕ ↦
          TauCeti.Probability.categoricalMeasure (pushforwardSimplex μ f hf)) := by
    rw [← Measure.map_prod_map (poissonMeasure r) (Measure.infinitePi fun _ : ℕ ↦ μ)
      measurable_id hfpi, Measure.map_id,
      Measure.infinitePi_map_pi (fun _ : ℕ ↦ μ) (f := fun _ ↦ f) (fun _ ↦ hf), hcat]
  have hcount : Measurable (fun z : ℕ × (ℕ → ι) ↦
      fun i : ι ↦ ((Finset.range z.1).filter fun j ↦ z.2 j = i).card) :=
    measurable_pi_iff.mpr fun i ↦ measurable_card_filter_comp id measurable_id i
  have hcomp_fun : (fun z : ℕ × (ℕ → α) ↦ fun i : ι ↦
        ((Finset.range z.1).filter fun j ↦ f (z.2 j) = i).card) =
      (fun z : ℕ × (ℕ → ι) ↦ fun i : ι ↦
        ((Finset.range z.1).filter fun j ↦ z.2 j = i).card) ∘
        Prod.map id (fun x j ↦ f (x j)) := rfl
  rw [hcomp_fun, ← Measure.map_map hcount (measurable_id.prodMap hfpi), hprod,
    TauCeti.Probability.map_card_filter_prod_poissonMeasure]
  rfl

end PoissonTools

/-! ### 2. Markov Prefix-Shift and Future Conditioning Theorems -/

section PrefixShift

/-- Shift an infinite trajectory `ω : ℕ → α` forward by `m` time steps. -/
def shiftPath {α : Type*} (m : ℕ) (ω : ℕ → α) (k : ℕ) : α :=
  ω (m + k)

/-- Definitional unfolding of `shiftPath`. -/
theorem shiftPath_def {α : Type*} (m : ℕ) :
    shiftPath (α := α) m = fun ω k ↦ ω (m + k) := by
  rfl

/-- Pointwise evaluation of `shiftPath`. -/
@[simp, grind =]
theorem shiftPath_apply {α : Type*} (m : ℕ) (ω : ℕ → α) (k : ℕ) :
    shiftPath m ω k = ω (m + k) := by
  rfl

/-- Shifting by `0` is the identity on trajectories. -/
@[simp, grind =]
theorem shiftPath_zero {α : Type*} (ω : ℕ → α) :
    shiftPath 0 ω = ω := by
  ext k
  simp [shiftPath_apply]

/-- Successive trajectory shifts add their offsets. -/
theorem shiftPath_add {α : Type*} (m n : ℕ) (ω : ℕ → α) :
    shiftPath m (shiftPath n ω) = shiftPath (n + m) ω := by
  ext k
  simp [shiftPath_apply, Nat.add_assoc]

/-- `shiftPath m` is measurable on the product σ-algebra `ℕ → α`. -/
@[fun_prop]
theorem measurable_shiftPath {α : Type*} [MeasurableSpace α] (m : ℕ) :
    Measurable (shiftPath (α := α) m) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (m + k)

private def shiftPrefix {X : Type*} (m b : ℕ) (u : Π _ : Finset.Iic (m + b), X) :
    Π _ : Finset.Iic b, X :=
  fun i ↦ u ⟨m + i.1, Finset.mem_Iic.2 (Nat.add_le_add_left (Finset.mem_Iic.1 i.2) m)⟩

private lemma measurable_shiftPrefix {X : Type*} [MeasurableSpace X] (m b : ℕ) :
    Measurable (shiftPrefix (X := X) m b) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

private def consIic {X : Type*} (b : ℕ) (p : (Π _ : Finset.Iic b, X) × X) :
    Π _ : Finset.Iic (b + 1), X :=
  fun i ↦ if h : i.1 ≤ b then p.1 ⟨i.1, Finset.mem_Iic.2 h⟩ else p.2

private lemma measurable_consIic {X : Type*} [MeasurableSpace X] (b : ℕ) :
    Measurable (consIic (X := X) b) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases h : i.1 ≤ b
  · have hfn : (fun p : (Π _ : Finset.Iic b, X) × X ↦ consIic b p i) =
        fun p ↦ p.1 ⟨i.1, Finset.mem_Iic.2 h⟩ := by
      funext p
      simp [consIic, h]
    rw [hfn]
    exact (measurable_pi_apply _).comp measurable_fst
  · have hfn : (fun p : (Π _ : Finset.Iic b, X) × X ↦ consIic b p i) = fun p ↦ p.2 := by
      funext p
      simp [consIic, h]
    rw [hfn]
    exact measurable_snd

private lemma consIic_frestrictLe {X : Type*} (b : ℕ) (ω : ℕ → X) :
    consIic b (Preorder.frestrictLe b ω, ω (b + 1)) = Preorder.frestrictLe (b + 1) ω := by
  ext i
  have hi : i.1 ≤ b + 1 := Finset.mem_Iic.1 i.2
  by_cases h : i.1 ≤ b
  · simp [consIic, h, Preorder.frestrictLe_apply]
  · have heq : i.1 = b + 1 := by omega
    simp [consIic, Preorder.frestrictLe_apply, heq]

private lemma traj_inhomMarkovStep_zero_eq {X : Type*} [MeasurableSpace X] (κ : ℕ → Kernel X X)
    [∀ n, IsMarkovKernel (κ n)] (x₀ : X) :
    Kernel.traj (X := fun _ ↦ X) (inhomMarkovStep κ) 0 (fun _ ↦ x₀) =
      inhomMarkovChainLaw (Measure.dirac x₀) κ := by
  let e : X ≃ᵐ ((_ : ↥(Finset.Iic (0 : ℕ))) → X) :=
    (MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ X).symm
  have he : e x₀ = fun _ ↦ x₀ := by
    ext i
    simp [e, MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
  rw [inhomMarkovChainLaw_def, Kernel.trajMeasure, Measure.map_dirac' e.measurable,
    Measure.dirac_bind (Kernel.measurable _), he]

private lemma traj_inhomMarkovStep_map_frestrictLe_shift {X : Type*} [MeasurableSpace X]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)] (m : ℕ) (p : Π _ : Finset.Iic m, X)
    (b : ℕ) :
    ((Kernel.traj (X := fun _ ↦ X) (inhomMarkovStep κ) m p).map (shiftPath m)).map
        (Preorder.frestrictLe b) =
      Kernel.partialTraj (X := fun _ ↦ X) (inhomMarkovStep (fun k ↦ κ (m + k))) 0 b
        (fun _ ↦ p ⟨m, Finset.mem_Iic.2 le_rfl⟩) := by
  induction b with
  | zero =>
    let π₀ : (Π _ : Finset.Iic m, X) → Π _ : Finset.Iic (0 : ℕ), X :=
      fun u _ ↦ u ⟨m, Finset.mem_Iic.2 le_rfl⟩
    have hπ₀ : Measurable π₀ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hcomp : Preorder.frestrictLe 0 ∘ shiftPath (α := X) m =
        π₀ ∘ Preorder.frestrictLe m := by
      ext ω i
      have hi0 : i.1 = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.1 i.2)
      simp [Preorder.frestrictLe_apply, shiftPath_apply, π₀, hi0]
    rw [Measure.map_map (Preorder.measurable_frestrictLe 0) (measurable_shiftPath m), hcomp,
      ← Measure.map_map hπ₀ (Preorder.measurable_frestrictLe m),
      Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
      Measure.map_dirac' hπ₀, Kernel.partialTraj_self, Kernel.id_apply]
  | succ b ih =>
    have hcomap : inhomMarkovStep κ (m + b) =
        (inhomMarkovStep (fun k ↦ κ (m + k)) b).comap (shiftPrefix m b)
          (measurable_shiftPrefix m b) := by
      ext1 u
      rw [Kernel.comap_apply, inhomMarkovStep_apply, inhomMarkovStep_apply]
      rfl
    have hcomp_prefix : Preorder.frestrictLe b ∘ shiftPath (α := X) m =
        shiftPrefix (X := X) m b ∘ Preorder.frestrictLe (m + b) := by
      ext ω i
      simp [Preorder.frestrictLe_apply, shiftPath_apply, shiftPrefix]
    have hcomp_pair :
        (fun ω : ℕ → X ↦ (Preorder.frestrictLe b ω, ω (b + 1))) ∘ shiftPath m =
          Prod.map (shiftPrefix m b) id ∘
            (fun ω : ℕ → X ↦ (Preorder.frestrictLe (m + b) ω, ω (m + b + 1))) := by
      funext ω
      ext <;> simp [Preorder.frestrictLe_apply, shiftPath_apply, shiftPrefix, Nat.add_assoc]
    have hprefix :
        (Kernel.partialTraj (X := fun _ ↦ X) (inhomMarkovStep κ) m (m + b) p).map
            (shiftPrefix m b) =
          Kernel.partialTraj (X := fun _ ↦ X) (inhomMarkovStep (fun k ↦ κ (m + k))) 0 b
            (fun _ ↦ p ⟨m, Finset.mem_Iic.2 le_rfl⟩) := by
      rw [← Kernel.traj_map_frestrictLe_apply (X := fun _ ↦ X) (κ := inhomMarkovStep κ) m
          (m + b) p,
        Measure.map_map (measurable_shiftPrefix m b) (Preorder.measurable_frestrictLe (m + b)),
        ← hcomp_prefix,
        ← Measure.map_map (Preorder.measurable_frestrictLe b) (measurable_shiftPath m)]
      exact ih
    have hpair_eq :
        ((Kernel.traj (X := fun _ ↦ X) (inhomMarkovStep κ) m p).map (shiftPath m)).map
            (fun ω ↦ (Preorder.frestrictLe b ω, ω (b + 1))) =
          (Kernel.traj (X := fun _ ↦ X) (inhomMarkovStep (fun k ↦ κ (m + k))) 0
            (fun _ ↦ p ⟨m, Finset.mem_Iic.2 le_rfl⟩)).map
            (fun ω ↦ (Preorder.frestrictLe b ω, ω (b + 1))) := by
      rw [Measure.map_map (by fun_prop) (measurable_shiftPath m), hcomp_pair,
        ← Measure.map_map ((measurable_shiftPrefix m b).prodMap measurable_id) (by fun_prop),
        ← Kernel.partialTraj_compProd_eq_map_traj (Nat.le_add_right m b), hcomap,
        Measure.map_prodMap_compProd_comap _ _ (measurable_shiftPrefix m b), hprefix,
        Kernel.partialTraj_compProd_eq_map_traj zero_le]
    have hcons := congrArg (Measure.map (consIic (X := X) b)) hpair_eq
    have hcomp1 : consIic b ∘ (fun ω : ℕ → X ↦ (Preorder.frestrictLe b ω, ω (b + 1))) =
        Preorder.frestrictLe (b + 1) := funext (consIic_frestrictLe b)
    rw [Measure.map_map (measurable_consIic b) (by fun_prop),
      Measure.map_map (measurable_consIic b) (by fun_prop), hcomp1,
      Kernel.traj_map_frestrictLe_apply] at hcons
    exact hcons

/-- Pushing forward the Ionescu–Tulcea future trajectory kernel
`Kernel.traj (inhomMarkovStep κ) m p` along `shiftPath m` yields the shifted inhomogeneous Markov
chain started at the time-`m` state `p ⟨m, _⟩`. -/
theorem traj_inhomMarkovStep_map_shiftPath {X : Type*} [MeasurableSpace X] (κ : ℕ → Kernel X X)
    [∀ n, IsMarkovKernel (κ n)] (m : ℕ) (p : Π _ : Finset.Iic m, X) :
    (Kernel.traj (X := fun _ ↦ X) (inhomMarkovStep κ) m p).map (shiftPath m) =
      inhomMarkovChainLaw (Measure.dirac (p ⟨m, Finset.mem_Iic.2 le_rfl⟩))
        (fun k ↦ κ (m + k)) := by
  have hlim : IsProjectiveLimit
      ((Kernel.traj (X := fun _ ↦ X) (inhomMarkovStep κ) m p).map (shiftPath m))
      (inducedFamily (X := fun _ ↦ X)
        (fun b ↦ Kernel.partialTraj (X := fun _ ↦ X)
          (inhomMarkovStep (fun k ↦ κ (m + k))) 0 b
          (fun _ ↦ p ⟨m, Finset.mem_Iic.2 le_rfl⟩))) := by
    rw [isProjectiveLimit_nat_iff
      (Kernel.isProjectiveMeasureFamily_partialTraj (X := fun _ ↦ X)
        (inhomMarkovStep (fun k ↦ κ (m + k))) _)]
    intro b
    rw [inducedFamily_Iic]
    exact traj_inhomMarkovStep_map_frestrictLe_shift κ m p b
  have _ : ∀ b : ℕ, IsFiniteMeasure
      (Kernel.partialTraj (X := fun _ ↦ X) (inhomMarkovStep (fun k ↦ κ (m + k))) 0 b
        (fun _ ↦ p ⟨m, Finset.mem_Iic.2 le_rfl⟩)) := fun _ ↦ inferInstance
  have heq :
      (Kernel.traj (X := fun _ ↦ X) (inhomMarkovStep κ) m p).map (shiftPath m) =
        Kernel.traj (X := fun _ ↦ X) (inhomMarkovStep (fun k ↦ κ (m + k))) 0
          (fun _ ↦ p ⟨m, Finset.mem_Iic.2 le_rfl⟩) := by
    rw [Kernel.traj_apply]
    exact (@IsProjectiveLimit.unique _ _ _ _ _ _ (fun _ ↦ inferInstance)
      (Kernel.isProjectiveLimit_trajFun (X := fun _ ↦ X)
        (inhomMarkovStep (fun k ↦ κ (m + k))) 0 _) hlim).symm
  exact heq.trans (traj_inhomMarkovStep_zero_eq (fun k ↦ κ (m + k)) _)

private lemma map_frestrictLe_inhomMarkovChainLaw_compProd_traj {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [SFinite μ₀] (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)] (m : ℕ) :
    ((inhomMarkovChainLaw μ₀ κ).map (Preorder.frestrictLe m)) ⊗ₘ
        Kernel.traj (X := fun _ ↦ X) (inhomMarkovStep κ) m =
      (inhomMarkovChainLaw μ₀ κ).map (fun ω ↦ (Preorder.frestrictLe m ω, ω)) := by
  have hproj : Measurable (fun ω : ℕ → X ↦ (Preorder.frestrictLe m ω, ω)) :=
    (Preorder.measurable_frestrictLe m).prodMk measurable_id
  have hstep :
      (Kernel.id ×ₖ Kernel.traj (X := fun _ ↦ X) (inhomMarkovStep κ) m) ∘ₖ
          Kernel.partialTraj (X := fun _ ↦ X) (inhomMarkovStep κ) 0 m =
        (Kernel.traj (X := fun _ ↦ X) (inhomMarkovStep κ) 0).map
          (fun ω ↦ (Preorder.frestrictLe m ω, ω)) := by
    ext x₀ : 1
    rw [Kernel.comp_apply, ← Measure.compProd_eq_comp_prod, Kernel.map_apply _ hproj]
    exact Kernel.partialTraj_compProd_traj (X := fun _ ↦ X) (κ := inhomMarkovStep κ) zero_le x₀
  rw [inhomMarkovChainLaw_def, Kernel.trajMeasure,
    Measure.map_comp _ _ (Preorder.measurable_frestrictLe m), Kernel.traj_map_frestrictLe,
    Measure.compProd_eq_comp_prod, Measure.comp_assoc, hstep, ← Measure.map_comp _ _ hproj]

/-- Exact prefix-shift conditioning identity for `inhomMarkovChainLaw`: the probability that the
prefix up to time `m` lies in `A` and the shifted future trajectory lies in `B` equals the
prefix-integral of the restarted inhomogeneous chain probability at `B`. -/
theorem inhomMarkovChainLaw_prefix_inter_shift {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [SFinite μ₀] (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)]
    (m : ℕ) {A : Set (Π _ : Finset.Iic m, X)} (hA : MeasurableSet A)
    {B : Set (ℕ → X)} (hB : MeasurableSet B) :
    inhomMarkovChainLaw μ₀ κ (Preorder.frestrictLe m ⁻¹' A ∩ shiftPath m ⁻¹' B) =
      ∫⁻ p in A,
        inhomMarkovChainLaw (Measure.dirac (p ⟨m, Finset.mem_Iic.2 le_rfl⟩))
          (fun k ↦ κ (m + k)) B
        ∂((inhomMarkovChainLaw μ₀ κ).map (Preorder.frestrictLe m)) := by
  have hproj : Measurable (fun ω : ℕ → X ↦ (Preorder.frestrictLe m ω, ω)) :=
    (Preorder.measurable_frestrictLe m).prodMk measurable_id
  have hpre : Preorder.frestrictLe m ⁻¹' A ∩ shiftPath m ⁻¹' B =
      (fun ω : ℕ → X ↦ (Preorder.frestrictLe m ω, ω)) ⁻¹' (A ×ˢ (shiftPath m ⁻¹' B)) := by
    ext ω
    simp [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
  have hB' : MeasurableSet (shiftPath m ⁻¹' B) := hB.preimage (measurable_shiftPath m)
  rw [hpre, ← Measure.map_apply hproj (hA.prod hB'),
    ← map_frestrictLe_inhomMarkovChainLaw_compProd_traj μ₀ κ m,
    Measure.compProd_apply_prod hA hB']
  refine setLIntegral_congr_fun hA fun p _ ↦ ?_
  rw [← Measure.map_apply (measurable_shiftPath m) hB, traj_inhomMarkovStep_map_shiftPath]

/-- Future conditioning upper bound for `inhomMarkovChainLaw`: if the restarted chain from every
terminal prefix state in `A` enters `B` with probability at most `C`, then the joint event has
probability at most `C * P(prefix ∈ A)`. -/
theorem inhomMarkovChainLaw_real_prefix_inter_shift_le {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [IsFiniteMeasure μ₀] (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)]
    (m : ℕ) {A : Set (Π _ : Finset.Iic m, X)} (hA : MeasurableSet A)
    {B : Set (ℕ → X)} (hB : MeasurableSet B) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ p ∈ A,
      (inhomMarkovChainLaw (Measure.dirac (p ⟨m, Finset.mem_Iic.2 le_rfl⟩))
        (fun k ↦ κ (m + k))).real B ≤ C) :
    (inhomMarkovChainLaw μ₀ κ).real (Preorder.frestrictLe m ⁻¹' A ∩ shiftPath m ⁻¹' B) ≤
      C * (inhomMarkovChainLaw μ₀ κ).real (Preorder.frestrictLe m ⁻¹' A) := by
  let ν := (inhomMarkovChainLaw μ₀ κ).map (Preorder.frestrictLe m)
  have hle : inhomMarkovChainLaw μ₀ κ (Preorder.frestrictLe m ⁻¹' A ∩ shiftPath m ⁻¹' B) ≤
      ENNReal.ofReal C * ν A := by
    rw [inhomMarkovChainLaw_prefix_inter_shift μ₀ κ m hA hB]
    calc
      ∫⁻ p in A,
          inhomMarkovChainLaw (Measure.dirac (p ⟨m, Finset.mem_Iic.2 le_rfl⟩))
            (fun k ↦ κ (m + k)) B ∂ν
        ≤ ∫⁻ _ in A, ENNReal.ofReal C ∂ν := by
          refine setLIntegral_mono' hA fun p hp ↦ ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ B)]
          exact ENNReal.ofReal_le_ofReal (hC p hp)
      _ = ENNReal.ofReal C * ν A := setLIntegral_const A (ENNReal.ofReal C)
  have hfin : ENNReal.ofReal C * ν A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν A)
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at hreal
  change (inhomMarkovChainLaw μ₀ κ).real (Preorder.frestrictLe m ⁻¹' A ∩ shiftPath m ⁻¹' B) ≤
    C * ν.real A at hreal
  rw [map_measureReal_apply (Preorder.measurable_frestrictLe m) hA] at hreal
  exact hreal

/-- Probability-measure specialization of `inhomMarkovChainLaw_real_prefix_inter_shift_le`. -/
theorem inhomMarkovChainLaw_real_prefix_inter_shift_le_const {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)]
    (m : ℕ) {A : Set (Π _ : Finset.Iic m, X)} (hA : MeasurableSet A)
    {B : Set (ℕ → X)} (hB : MeasurableSet B) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ p ∈ A,
      (inhomMarkovChainLaw (Measure.dirac (p ⟨m, Finset.mem_Iic.2 le_rfl⟩))
        (fun k ↦ κ (m + k))).real B ≤ C) :
    (inhomMarkovChainLaw μ₀ κ).real (Preorder.frestrictLe m ⁻¹' A ∩ shiftPath m ⁻¹' B) ≤ C := by
  have h1 := inhomMarkovChainLaw_real_prefix_inter_shift_le μ₀ κ m hA hB hC0 hC
  have hprob : (inhomMarkovChainLaw μ₀ κ).real (Preorder.frestrictLe m ⁻¹' A) ≤ 1 :=
    measureReal_le_one
  exact h1.trans (mul_le_of_le_one_right hC0 hprob)

/-- Exact prefix-shift conditioning identity for time-homogeneous `markovChainLaw`. -/
theorem markovChainLaw_prefix_inter_shift {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (κ : Kernel X X) [IsMarkovKernel κ]
    (m : ℕ) {A : Set (Π _ : Finset.Iic m, X)} (hA : MeasurableSet A)
    {B : Set (ℕ → X)} (hB : MeasurableSet B) :
    TauCeti.Probability.markovChainLaw ν κ (Preorder.frestrictLe m ⁻¹' A ∩ shiftPath m ⁻¹' B) =
      ∫⁻ p in A,
        TauCeti.Probability.markovChainLaw
          (Measure.dirac (p ⟨m, Finset.mem_Iic.2 le_rfl⟩)) κ B
        ∂((TauCeti.Probability.markovChainLaw ν κ).map (Preorder.frestrictLe m)) := by
  simpa only [inhomMarkovChainLaw_const] using
    inhomMarkovChainLaw_prefix_inter_shift ν (fun _ ↦ κ) m hA hB

/-- Future conditioning upper bound for time-homogeneous `markovChainLaw`. -/
theorem markovChainLaw_real_prefix_inter_shift_le {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (κ : Kernel X X) [IsMarkovKernel κ]
    (m : ℕ) {A : Set (Π _ : Finset.Iic m, X)} (hA : MeasurableSet A)
    {B : Set (ℕ → X)} (hB : MeasurableSet B) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ p ∈ A,
      (TauCeti.Probability.markovChainLaw
        (Measure.dirac (p ⟨m, Finset.mem_Iic.2 le_rfl⟩)) κ).real B ≤ C) :
    (TauCeti.Probability.markovChainLaw ν κ).real
        (Preorder.frestrictLe m ⁻¹' A ∩ shiftPath m ⁻¹' B) ≤
      C * (TauCeti.Probability.markovChainLaw ν κ).real (Preorder.frestrictLe m ⁻¹' A) := by
  simpa only [inhomMarkovChainLaw_const] using
    inhomMarkovChainLaw_real_prefix_inter_shift_le ν (fun _ ↦ κ) m hA hB hC0 (by
      simpa only [inhomMarkovChainLaw_const] using hC)

/-- Probability-measure specialization of `markovChainLaw_real_prefix_inter_shift_le`. -/
theorem markovChainLaw_real_prefix_inter_shift_le_const {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X) [IsMarkovKernel κ]
    (m : ℕ) {A : Set (Π _ : Finset.Iic m, X)} (hA : MeasurableSet A)
    {B : Set (ℕ → X)} (hB : MeasurableSet B) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ p ∈ A,
      (TauCeti.Probability.markovChainLaw
        (Measure.dirac (p ⟨m, Finset.mem_Iic.2 le_rfl⟩)) κ).real B ≤ C) :
    (TauCeti.Probability.markovChainLaw ν κ).real
        (Preorder.frestrictLe m ⁻¹' A ∩ shiftPath m ⁻¹' B) ≤ C := by
  simpa only [inhomMarkovChainLaw_const] using
    inhomMarkovChainLaw_real_prefix_inter_shift_le_const ν (fun _ ↦ κ) m hA hB hC0 (by
      simpa only [inhomMarkovChainLaw_const] using hC)

end PrefixShift

/-! ### 3. Galton–Watson Step Kernel and Lower Bound (`Th:galton` / `Eq:GL`) -/

section GaltonLowerBound

/-- One-step Galton–Watson transition kernel `k ↦ μ.convolutionPower k` on `ℕ`. -/
def gwStepKernel (μ : Measure ℕ) : Kernel ℕ ℕ where
  toFun := μ.convolutionPower
  measurable' := measurable_of_countable _

/-- Definitional unfolding of `gwStepKernel`. -/
theorem gwStepKernel_def (μ : Measure ℕ) :
    gwStepKernel μ = ⟨μ.convolutionPower, measurable_of_countable _⟩ := by
  rfl

/-- Pointwise evaluation of `gwStepKernel`. -/
@[simp, grind =]
theorem gwStepKernel_apply (μ : Measure ℕ) (k : ℕ) :
    gwStepKernel μ k = μ.convolutionPower k := by
  rfl

/-- `gwStepKernel μ` is a Markov kernel whenever `μ` is a probability measure. -/
instance instIsMarkovKernelGwStepKernel (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsMarkovKernel (gwStepKernel μ) :=
  ⟨fun _ ↦ by rw [gwStepKernel_apply]; infer_instance⟩

/-- Composing a measure `ν` on `ℕ` with `gwStepKernel μ` gives `compoundRandomSumMeasure ν μ`. -/
theorem gwStepKernel_comp_measure (ν μ : Measure ℕ) :
    gwStepKernel μ ∘ₘ ν = compoundRandomSumMeasure ν μ := by
  have hfun : ⇑(gwStepKernel μ) = μ.convolutionPower := funext (gwStepKernel_apply μ)
  rw [hfun, compoundRandomSumMeasure_def]

/-- The time-`t` marginal of the homogeneous Markov chain driven by `gwStepKernel μ` starting from
`i` ancestors is `gwTransitionMeasure μ i t`. -/
theorem markovChainLaw_gwStepKernel_map_eval (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (i t : ℕ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac i) (gwStepKernel μ)).map
        (fun ω ↦ ω t) =
      gwTransitionMeasure μ i t := by
  induction t with
  | zero =>
    rw [TauCeti.Probability.markovChainLaw_map_eval_zero, gwTransitionMeasure_zero]
  | succ t ih =>
    rw [TauCeti.Probability.markovChainLaw_map_eval_succ, ih, gwStepKernel_comp_measure,
      gwTransitionMeasure_succ]

/-- The time-`t` marginal of the homogeneous Markov chain driven by `gwStepKernel μ` starting from
a single ancestor is `gwDescendantMeasure μ t`. -/
theorem markovChainLaw_dirac_one_gwStepKernel_map_eval (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (t : ℕ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac 1) (gwStepKernel μ)).map
        (fun ω ↦ ω t) =
      gwDescendantMeasure μ t := by
  rw [markovChainLaw_gwStepKernel_map_eval, gwDescendantMeasure_def]

/-- The mean generation-`t` population size for a Poisson Galton–Watson process with rate `θ` is
`θ ^ t`. -/
theorem offspringMean_gwDescendantMeasure_poisson (θ : ℝ≥0) (t : ℕ) :
    offspringMean (gwDescendantMeasure (poissonMeasure θ) t) = (θ : ℝ) ^ t := by
  rw [offspringMean_gwDescendantMeasure, offspringMean_poissonMeasure]

/-- The generation-`t` variance for a supercritical Poisson Galton–Watson process with rate
`θ > 1` equals `(θ ^ (2 * t) - θ ^ t) / (θ - 1)`. -/
theorem variance_gwDescendantMeasure_poisson {θ : ℝ≥0} (hθ : 1 < (θ : ℝ)) (t : ℕ) :
    ∫ k : ℕ, ((k : ℝ) - (θ : ℝ) ^ t) ^ 2 ∂gwDescendantMeasure (poissonMeasure θ) t =
      ((θ : ℝ) ^ (2 * t) - (θ : ℝ) ^ t) / ((θ : ℝ) - 1) := by
  have hθ1 : (θ : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hθ.ne'
  induction t with
  | zero =>
    simp [gwDescendantMeasure_zero]
  | succ t ih =>
    have hrec := variance_gwDescendantMeasure_succ (poissonMeasure θ)
      (integrable_sq_poissonMeasure θ) t
    rw [offspringMean_poissonMeasure, integral_sub_mean_sq_poissonMeasure, ih] at hrec
    rw [hrec]
    field_simp [hθ1]
    rw [show 2 * (t + 1) = 2 * t + 2 by ring]
    ring

/-- Single-generation Chebyshev lower-tail bound for a supercritical Poisson Galton–Watson process
(`θ > 1`, `0 < x < 1`, `1 ≤ t`). -/
theorem galton_single_step_prob_le {θ : ℝ≥0} (hθ : 1 < (θ : ℝ)) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) {t : ℕ} (ht : 1 ≤ t) :
    (gwDescendantMeasure (poissonMeasure θ) t).real
        {k : ℕ | (k : ℝ) ≤ x ^ t * (θ : ℝ) ^ t} ≤
      (1 - x) ^ (-2 : ℝ) / ((θ : ℝ) - 1) := by
  let ν := gwDescendantMeasure (poissonMeasure θ) t
  have hxt_lt : x ^ t < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  have hxt_le : x ^ t ≤ x := pow_le_of_le_one hx0.le hx1.le (by omega)
  have hθt_pos : (0 : ℝ) < (θ : ℝ) ^ t := by positivity
  have hc_pos : 0 < (1 - x ^ t) * (θ : ℝ) ^ t := mul_pos (sub_pos.mpr hxt_lt) hθt_pos
  have hmem : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
      (integrable_sq_gwDescendantMeasure (poissonMeasure θ) (integrable_sq_poissonMeasure θ) t)
  have hmean : ν[fun k : ℕ ↦ (k : ℝ)] = (θ : ℝ) ^ t :=
    offspringMean_gwDescendantMeasure_poisson θ t
  have hvar : variance (fun k : ℕ ↦ (k : ℝ)) ν =
      ((θ : ℝ) ^ (2 * t) - (θ : ℝ) ^ t) / ((θ : ℝ) - 1) := by
    rw [variance_eq_integral (measurable_of_countable _).aemeasurable, hmean]
    exact variance_gwDescendantMeasure_poisson hθ t
  have hsub : {k : ℕ | (k : ℝ) ≤ x ^ t * (θ : ℝ) ^ t} ⊆
      {k : ℕ | (1 - x ^ t) * (θ : ℝ) ^ t ≤ |(k : ℝ) - ν[fun k : ℕ ↦ (k : ℝ)]|} := by
    intro k hk
    rw [Set.mem_ofPred_eq, hmean]
    calc
      (1 - x ^ t) * (θ : ℝ) ^ t = (θ : ℝ) ^ t - x ^ t * (θ : ℝ) ^ t := by ring
      _ ≤ (θ : ℝ) ^ t - (k : ℝ) := sub_le_sub_left hk _
      _ ≤ |(k : ℝ) - (θ : ℝ) ^ t| := by
        rw [abs_sub_comm]
        exact le_abs_self _
  have hcheb := meas_ge_le_variance_div_sq hmem hc_pos
  have hreal : ν.real {k : ℕ | (k : ℝ) ≤ x ^ t * (θ : ℝ) ^ t} ≤
      variance (fun k : ℕ ↦ (k : ℝ)) ν / ((1 - x ^ t) * (θ : ℝ) ^ t) ^ 2 := by
    have h1 := measureReal_mono (μ := ν) hsub
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    have hnn : 0 ≤ variance (fun k : ℕ ↦ (k : ℝ)) ν / ((1 - x ^ t) * (θ : ℝ) ^ t) ^ 2 :=
      div_nonneg (variance_nonneg _ _) (sq_nonneg _)
    rw [ENNReal.toReal_ofReal hnn] at h2
    exact h1.trans h2
  refine hreal.trans ?_
  rw [hvar]
  have hnum : (θ : ℝ) ^ (2 * t) - (θ : ℝ) ^ t ≤ ((θ : ℝ) ^ t) ^ 2 := by
    rw [show 2 * t = t * 2 by ring, pow_mul]
    exact sub_le_self _ hθt_pos.le
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have h1x_le : 1 - x ≤ 1 - x ^ t := sub_le_sub_left hxt_le 1
  have hsq : (1 - x) ^ 2 ≤ (1 - x ^ t) ^ 2 := by
    nlinarith [h1x_pos, h1x_le]
  calc
    (((θ : ℝ) ^ (2 * t) - (θ : ℝ) ^ t) / ((θ : ℝ) - 1)) / ((1 - x ^ t) * (θ : ℝ) ^ t) ^ 2
      ≤ (((θ : ℝ) ^ t) ^ 2 / ((θ : ℝ) - 1)) / ((1 - x ^ t) * (θ : ℝ) ^ t) ^ 2 := by
        gcongr
    _ = ((1 - x ^ t) ^ 2)⁻¹ / ((θ : ℝ) - 1) := by
        have h1xt_ne : 1 - x ^ t ≠ 0 := (sub_pos.mpr hxt_lt).ne'
        have hθ1 : (θ : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hθ.ne'
        have hθt_ne : (θ : ℝ) ^ t ≠ 0 := hθt_pos.ne'
        field_simp [h1xt_ne, hθ1, hθt_ne]
    _ ≤ ((1 - x) ^ 2)⁻¹ / ((θ : ℝ) - 1) := by
        gcongr
    _ = (1 - x) ^ (-2 : ℝ) / ((θ : ℝ) - 1) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1x_pos.le,
          Real.rpow_natCast]

/-- Lower bound on simultaneous survival above `(x * θ) ^ t` over generations `1 ≤ t ≤ n` for any
process whose generation-`t` marginals are `gwDescendantMeasure (poissonMeasure θ) t`. -/
theorem poisson_gw_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} {θ : ℝ≥0} (hθ : 1 < (θ : ℝ))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (n : ℕ)
    (hZ : ∀ t ∈ Finset.Icc 1 n, HasLaw (Z t) (gwDescendantMeasure (poissonMeasure θ) t) P) :
    1 - (n : ℝ) * (1 - x) ^ (-2 : ℝ) / ((θ : ℝ) - 1) ≤
      P.real {ω | ∀ t ∈ Finset.Icc 1 n, (x * (θ : ℝ)) ^ t ≤ (Z t ω : ℝ)} := by
  let S : Set Ω := {ω | ∀ t ∈ Finset.Icc 1 n, (x * (θ : ℝ)) ^ t ≤ (Z t ω : ℝ)}
  have hS_null : NullMeasurableSet S P := by
    have hEq : S = ⋂ t : {t : ℕ // t ∈ Finset.Icc 1 n},
        {ω | (x * (θ : ℝ)) ^ t.1 ≤ (Z t.1 ω : ℝ)} := by
      ext ω
      simp [S]
    rw [hEq]
    refine NullMeasurableSet.iInter fun t ↦ ?_
    have hpre : {ω | (x * (θ : ℝ)) ^ t.1 ≤ (Z t.1 ω : ℝ)} =
        Z t.1 ⁻¹' {k : ℕ | (x * (θ : ℝ)) ^ t.1 ≤ (k : ℝ)} := rfl
    rw [hpre]
    exact (hZ t.1 t.2).aemeasurable.nullMeasurable MeasurableSet.of_discrete
  have hcompl : Sᶜ = ⋃ t ∈ Finset.Icc 1 n, {ω | (Z t ω : ℝ) < (x * (θ : ℝ)) ^ t} := by
    ext ω
    simp [S, and_assoc]
  have hstep : ∀ t ∈ Finset.Icc 1 n,
      P.real {ω | (Z t ω : ℝ) < (x * (θ : ℝ)) ^ t} ≤ (1 - x) ^ (-2 : ℝ) / ((θ : ℝ) - 1) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hsub : {ω | (Z t ω : ℝ) < (x * (θ : ℝ)) ^ t} ⊆
        {ω | (Z t ω : ℝ) ≤ x ^ t * (θ : ℝ) ^ t} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      rw [mul_pow] at hω
      exact hω.le
    calc
      P.real {ω | (Z t ω : ℝ) < (x * (θ : ℝ)) ^ t}
        ≤ P.real {ω | (Z t ω : ℝ) ≤ x ^ t * (θ : ℝ) ^ t} := measureReal_mono hsub
      _ = (gwDescendantMeasure (poissonMeasure θ) t).real
            {k : ℕ | (k : ℝ) ≤ x ^ t * (θ : ℝ) ^ t} := by
          rw [← (hZ t ht).map_eq, map_measureReal_apply_of_aemeasurable (hZ t ht).aemeasurable
            MeasurableSet.of_discrete]
          rfl
      _ ≤ (1 - x) ^ (-2 : ℝ) / ((θ : ℝ) - 1) :=
          galton_single_step_prob_le hθ hx0 hx1 ht1
  have hunion : P.real Sᶜ ≤ (n : ℝ) * (1 - x) ^ (-2 : ℝ) / ((θ : ℝ) - 1) := by
    rw [hcompl]
    calc
      P.real (⋃ t ∈ Finset.Icc 1 n, {ω | (Z t ω : ℝ) < (x * (θ : ℝ)) ^ t})
        ≤ ∑ t ∈ Finset.Icc 1 n, P.real {ω | (Z t ω : ℝ) < (x * (θ : ℝ)) ^ t} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ Finset.Icc 1 n, (1 - x) ^ (-2 : ℝ) / ((θ : ℝ) - 1) :=
          Finset.sum_le_sum hstep
      _ = (n : ℝ) * (1 - x) ^ (-2 : ℝ) / ((θ : ℝ) - 1) := by
          simp [Nat.card_Icc, mul_div_assoc]
  have hcomp_prob := probReal_compl_eq_one_sub₀ hS_null
  change 1 - (n : ℝ) * (1 - x) ^ (-2 : ℝ) / ((θ : ℝ) - 1) ≤ P.real S
  linarith

/-- Specialization of `poisson_gw_lower_bound` to `gwTreeMeasure (poissonMeasure θ)`. -/
theorem gwTreeMeasure_poisson_lower_bound {θ : ℝ≥0} (hθ : 1 < (θ : ℝ)) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) (n : ℕ) :
    1 - (n : ℝ) * (1 - x) ^ (-2 : ℝ) / ((θ : ℝ) - 1) ≤
      (gwTreeMeasure (poissonMeasure θ)).real
        {ω | ∀ t ∈ Finset.Icc 1 n, (x * (θ : ℝ)) ^ t ≤ (ulamHarrisGenSize ω t : ℝ)} := by
  refine poisson_gw_lower_bound hθ hx0 hx1 n fun t _ ↦ ?_
  exact ⟨(measurable_ulamHarrisGenSize t).aemeasurable,
    gwTreeMeasure_map_ulamHarrisGenSize (poissonMeasure θ) t⟩

/-- Specialization of `poisson_gw_lower_bound` to the homogeneous Markov chain
`markovChainLaw (Measure.dirac 1) (gwStepKernel (poissonMeasure θ))`. -/
theorem markovChainLaw_poisson_gw_lower_bound {θ : ℝ≥0} (hθ : 1 < (θ : ℝ)) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) (n : ℕ) :
    1 - (n : ℝ) * (1 - x) ^ (-2 : ℝ) / ((θ : ℝ) - 1) ≤
      (TauCeti.Probability.markovChainLaw (Measure.dirac 1)
        (gwStepKernel (poissonMeasure θ))).real
        {ω | ∀ t ∈ Finset.Icc 1 n, (x * (θ : ℝ)) ^ t ≤ (ω t : ℝ)} := by
  refine poisson_gw_lower_bound hθ hx0 hx1 n fun t _ ↦ ?_
  exact ⟨(measurable_pi_apply t).aemeasurable,
    markovChainLaw_dirac_one_gwStepKernel_map_eval (poissonMeasure θ) t⟩

end GaltonLowerBound

/-! ### 4. Time-Dependent Galton–Watson Upper Bound (`Th:tdG`) -/

section GaltonUpperBound

/-- General expectation-based Markov upper-envelope lower bound: if `Z t` is integrable with
`𝔼[Z t] ≤ K₀ * N ^ t` for all `t ≥ 1`, then `Z t ≤ K * N ^ t * B ^ t` simultaneously for all
`t ≥ 1` with probability at least `1 - K₀ / (K * (B - 1))`. -/
theorem tdG_bound_of_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hZm : ∀ t, AEMeasurable (Z t) P)
    {N K₀ : ℝ} (hN : 0 ≤ N) (hK₀ : 0 ≤ K₀)
    (hInt : ∀ t ≥ 1, Integrable (fun ω ↦ (Z t ω : ℝ)) P)
    (hMean : ∀ t ≥ 1, ∫ ω, (Z t ω : ℝ) ∂P ≤ K₀ * N ^ t)
    {B K : ℝ} (hB : 1 < B) (hK : 0 < K) :
    1 - K₀ / (K * (B - 1)) ≤ P.real {ω | ∀ t ≥ 1, (Z t ω : ℝ) ≤ K * N ^ t * B ^ t} := by
  let S : Set Ω := {ω | ∀ t ≥ 1, (Z t ω : ℝ) ≤ K * N ^ t * B ^ t}
  have hS_null : NullMeasurableSet S P := by
    have hEq : S = ⋂ t : {t : ℕ // 1 ≤ t}, {ω | (Z t.1 ω : ℝ) ≤ K * N ^ t.1 * B ^ t.1} := by
      ext ω
      simp [S]
    rw [hEq]
    refine NullMeasurableSet.iInter fun t ↦ ?_
    have hpre : {ω | (Z t.1 ω : ℝ) ≤ K * N ^ t.1 * B ^ t.1} =
        Z t.1 ⁻¹' {k : ℕ | (k : ℝ) ≤ K * N ^ t.1 * B ^ t.1} := rfl
    rw [hpre]
    exact (hZm t.1).nullMeasurable MeasurableSet.of_discrete
  have hcompl : Sᶜ =
      ⋃ k : ℕ, {ω | K * N ^ (k + 1) * B ^ (k + 1) < (Z (k + 1) ω : ℝ)} := by
    ext ω
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht, hlt⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
      exact ⟨k, hlt⟩
    · rintro ⟨k, hlt⟩
      exact ⟨k + 1, by omega, hlt⟩
  have hB0 : 0 < B := by linarith
  have hB1 : 0 < B - 1 := sub_pos.mpr hB
  rcases eq_or_lt_of_le hN with rfl | hN_pos
  · have hzero :
        ∀ k : ℕ, P {ω | K * (0 : ℝ) ^ (k + 1) * B ^ (k + 1) < (Z (k + 1) ω : ℝ)} = 0 := by
      intro k
      have hk1 : 1 ≤ k + 1 := by omega
      have h0 : ∫ ω, (Z (k + 1) ω : ℝ) ∂P = 0 :=
        le_antisymm (by simpa [zero_pow (Nat.succ_ne_zero k)] using hMean (k + 1) hk1)
          (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      have hae : ∀ᵐ ω ∂P, (Z (k + 1) ω : ℝ) = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ Nat.cast_nonneg _) (hInt (k + 1) hk1)).mp h0
      rw [zero_pow (Nat.succ_ne_zero k), mul_zero, zero_mul]
      have hle_null : {ω | (0 : ℝ) < (Z (k + 1) ω : ℝ)} ⊆ {ω | ¬ (Z (k + 1) ω : ℝ) = 0} :=
        fun ω hω ↦ ne_of_gt hω
      exact measure_mono_null hle_null (ae_iff.mp hae)
    have hnull : P Sᶜ = 0 := by
      rw [hcompl]
      exact measure_iUnion_null hzero
    have hcomp_prob := probReal_compl_eq_one_sub₀ hS_null
    have hS1 : P.real S = 1 := by
      rw [Measure.real, hnull, ENNReal.toReal_zero] at hcomp_prob
      linarith
    change 1 - K₀ / (K * (B - 1)) ≤ P.real S
    rw [hS1]
    have hnonneg : 0 ≤ K₀ / (K * (B - 1)) := div_nonneg hK₀ (mul_pos hK hB1).le
    linarith
  · have hterm : ∀ k : ℕ,
        P {ω | K * N ^ (k + 1) * B ^ (k + 1) < (Z (k + 1) ω : ℝ)} ≤
          ENNReal.ofReal ((K₀ / K) * (B⁻¹) ^ (k + 1)) := by
      intro k
      have hk1 : 1 ≤ k + 1 := by omega
      have hden_pos : 0 < K * N ^ (k + 1) * B ^ (k + 1) := by positivity
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) (hInt (k + 1) hk1)
        (K * N ^ (k + 1) * B ^ (k + 1))
      have hle_real : P.real {ω | K * N ^ (k + 1) * B ^ (k + 1) ≤ (Z (k + 1) ω : ℝ)} ≤
          (K₀ / K) * (B⁻¹) ^ (k + 1) := by
        have h1 : (K * N ^ (k + 1) * B ^ (k + 1)) *
            P.real {ω | K * N ^ (k + 1) * B ^ (k + 1) ≤ (Z (k + 1) ω : ℝ)} ≤
            K₀ * N ^ (k + 1) :=
          hmarkov.trans (hMean (k + 1) hk1)
        have h2 := (le_div_iff₀' hden_pos).mpr h1
        refine h2.trans_eq ?_
        have hN_ne : N ^ (k + 1) ≠ 0 := pow_ne_zero _ hN_pos.ne'
        have hB_ne : B ^ (k + 1) ≠ 0 := pow_ne_zero _ hB0.ne'
        rw [inv_pow]
        field_simp [hK.ne', hN_ne, hB_ne]
      have hsub_le :
          P {ω | K * N ^ (k + 1) * B ^ (k + 1) < (Z (k + 1) ω : ℝ)} ≤
            P {ω | K * N ^ (k + 1) * B ^ (k + 1) ≤ (Z (k + 1) ω : ℝ)} :=
        measure_mono fun ω hω ↦ by
          rw [Set.mem_ofPred_eq] at hω ⊢
          exact hω.le
      calc
        P {ω | K * N ^ (k + 1) * B ^ (k + 1) < (Z (k + 1) ω : ℝ)}
          ≤ P {ω | K * N ^ (k + 1) * B ^ (k + 1) ≤ (Z (k + 1) ω : ℝ)} := hsub_le
        _ = ENNReal.ofReal
              (P.real {ω | K * N ^ (k + 1) * B ^ (k + 1) ≤ (Z (k + 1) ω : ℝ)}) :=
            (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
        _ ≤ ENNReal.ofReal ((K₀ / K) * (B⁻¹) ^ (k + 1)) :=
            ENNReal.ofReal_le_ofReal hle_real
    have hBinv_lt : B⁻¹ < 1 := inv_lt_one_of_one_lt₀ hB
    have hgeom : HasSum (fun k : ℕ ↦ (K₀ / K) * (B⁻¹) ^ (k + 1)) (K₀ / (K * (B - 1))) := by
      have hg := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hB0.le) hBinv_lt).mul_left
        ((K₀ / K) * B⁻¹)
      have hfun : (fun k : ℕ ↦ (K₀ / K) * B⁻¹ * (B⁻¹) ^ k) =
          fun k : ℕ ↦ (K₀ / K) * (B⁻¹) ^ (k + 1) := by
        funext k
        rw [pow_succ', mul_assoc]
      have hval : (K₀ / K) * B⁻¹ * (1 - B⁻¹)⁻¹ = K₀ / (K * (B - 1)) := by
        have h1b : 1 - B⁻¹ ≠ 0 := sub_ne_zero.mpr hBinv_lt.ne'
        field_simp [hK.ne', hB0.ne', hB1.ne', h1b]
      rwa [hfun, hval] at hg
    have hunion : P Sᶜ ≤ ENNReal.ofReal (K₀ / (K * (B - 1))) := by
      rw [hcompl]
      calc
        P (⋃ k : ℕ, {ω | K * N ^ (k + 1) * B ^ (k + 1) < (Z (k + 1) ω : ℝ)})
          ≤ ∑' k : ℕ, P {ω | K * N ^ (k + 1) * B ^ (k + 1) < (Z (k + 1) ω : ℝ)} :=
            measure_iUnion_le _
        _ ≤ ∑' k : ℕ, ENNReal.ofReal ((K₀ / K) * (B⁻¹) ^ (k + 1)) :=
            tsum_le_tsum hterm
        _ = ENNReal.ofReal (K₀ / (K * (B - 1))) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom.summable,
              hgeom.tsum_eq]
    have hreal : P.real Sᶜ ≤ K₀ / (K * (B - 1)) := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hunion
      rwa [ENNReal.toReal_ofReal (div_nonneg hK₀ (mul_pos hK hB1).le)] at h
    have hcomp_prob := probReal_compl_eq_one_sub₀ hS_null
    change 1 - K₀ / (K * (B - 1)) ≤ P.real S
    linarith

/-- Finite offspring mean propagates across time-inhomogeneous Galton–Watson marginals. -/
theorem hasFiniteOffspringMean_inhomMarginal_gwStepKernel (μ : ℕ → Measure ℕ) (K₀ : ℕ)
    (hμ : ∀ t, HasFiniteOffspringMean (μ t)) (t : ℕ) :
    HasFiniteOffspringMean (inhomMarginal (Measure.dirac K₀) (fun s ↦ gwStepKernel (μ s)) t) := by
  induction t with
  | zero =>
    rw [inhomMarginal_zero]
    infer_instance
  | succ t ih =>
    have := hμ t
    rw [inhomMarginal_succ, gwStepKernel_comp_measure]
    infer_instance

/-- Exact product formula for the mean population size at generation `t` of an inhomogeneous
Galton–Watson chain starting at `K₀`. -/
theorem offspringMean_inhomMarginal_gwStepKernel (μ : ℕ → Measure ℕ) (K₀ : ℕ)
    (hμ : ∀ t, HasFiniteOffspringMean (μ t)) (t : ℕ) :
    offspringMean (inhomMarginal (Measure.dirac K₀) (fun s ↦ gwStepKernel (μ s)) t) =
      (K₀ : ℝ) * ∏ i ∈ Finset.range t, offspringMean (μ i) := by
  induction t with
  | zero =>
    simp [inhomMarginal_zero]
  | succ t ih =>
    have := hasFiniteOffspringMean_inhomMarginal_gwStepKernel μ K₀ hμ t
    have := hμ t
    rw [inhomMarginal_succ, gwStepKernel_comp_measure, offspringMean_compoundRandomSumMeasure, ih,
      Finset.prod_range_succ, mul_assoc]

/-- Upper bound `offspringMean (ν t) ≤ K₀ * N ^ t` when `offspringMean (μ t) ≤ N` for all `t`. -/
theorem offspringMean_inhomMarginal_gwStepKernel_le (μ : ℕ → Measure ℕ) (K₀ : ℕ) {N : ℝ}
    (hμ : ∀ t, HasFiniteOffspringMean (μ t)) (hN : ∀ t, offspringMean (μ t) ≤ N) (t : ℕ) :
    offspringMean (inhomMarginal (Measure.dirac K₀) (fun s ↦ gwStepKernel (μ s)) t) ≤
      (K₀ : ℝ) * N ^ t := by
  rw [offspringMean_inhomMarginal_gwStepKernel μ K₀ hμ t]
  have hprod : ∏ i ∈ Finset.range t, offspringMean (μ i) ≤ ∏ _ ∈ Finset.range t, N :=
    Finset.prod_le_prod₀ (fun i _ ↦ offspringMean_nonneg (μ i)) (fun i _ ↦ hN i)
  simpa using mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg K₀)

/-- Time-dependent Galton–Watson upper-envelope bound for any process `(Z t)` on a probability
space `(Ω, P)` whose time-`t` marginals match the inhomogeneous Galton–Watson marginals
starting at `K₀`. -/
theorem inhomGW_tdG_bound_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} {μ : ℕ → Measure ℕ} (K₀ : ℕ) {N : ℝ}
    (hμ : ∀ t, HasFiniteOffspringMean (μ t)) (hN : ∀ t, offspringMean (μ t) ≤ N)
    (hZ : ∀ t, HasLaw (Z t)
      (inhomMarginal (Measure.dirac K₀) (fun s ↦ gwStepKernel (μ s)) t) P)
    {B K : ℝ} (hB : 1 < B) (hK : 0 < K) :
    1 - (K₀ : ℝ) / (K * (B - 1)) ≤ P.real {ω | ∀ t ≥ 1, (Z t ω : ℝ) ≤ K * N ^ t * B ^ t} := by
  have hN0 : 0 ≤ N := (offspringMean_nonneg (μ 0)).trans (hN 0)
  refine tdG_bound_of_integral_le (fun t ↦ (hZ t).aemeasurable) hN0 (Nat.cast_nonneg K₀) ?_ ?_
    hB hK
  · intro t _
    have hfin := hasFiniteOffspringMean_inhomMarginal_gwStepKernel μ K₀ hμ t
    exact (hZ t).integrable_comp hfin.integrable_natCast
  · intro t _
    have hfin := hasFiniteOffspringMean_inhomMarginal_gwStepKernel μ K₀ hμ t
    have hint : ∫ ω, (Z t ω : ℝ) ∂P =
        offspringMean (inhomMarginal (Measure.dirac K₀) (fun s ↦ gwStepKernel (μ s)) t) := by
      rw [offspringMean_def]
      exact (hZ t).integral_comp (measurable_of_countable _).aestronglyMeasurable
    rw [hint]
    exact offspringMean_inhomMarginal_gwStepKernel_le μ K₀ hμ hN t

/-- Time-dependent Galton–Watson upper-envelope bound for the canonical Ionescu–Tulcea
inhomogeneous Galton–Watson trajectory measure
`inhomMarkovChainLaw (Measure.dirac K₀) (fun t ↦ gwStepKernel (μ t))`. -/
theorem inhomGW_tdG_bound (μ : ℕ → Measure ℕ) (K₀ : ℕ) {N : ℝ}
    (hμ : ∀ t, HasFiniteOffspringMean (μ t)) (hN : ∀ t, offspringMean (μ t) ≤ N)
    {B K : ℝ} (hB : 1 < B) (hK : 0 < K) :
    1 - (K₀ : ℝ) / (K * (B - 1)) ≤
      (inhomMarkovChainLaw (Measure.dirac K₀) (fun t ↦ gwStepKernel (μ t))).real
        {ω | ∀ t ≥ 1, (ω t : ℝ) ≤ K * N ^ t * B ^ t} := by
  have : ∀ t, IsProbabilityMeasure (μ t) := fun t ↦ (hμ t).toIsProbabilityMeasure
  refine inhomGW_tdG_bound_of_hasLaw K₀ hμ hN (fun t ↦ ?_) hB hK
  exact ⟨(measurable_pi_apply t).aemeasurable,
    inhomMarkovChainLaw_map_eval (Measure.dirac K₀) (fun s ↦ gwStepKernel (μ s)) t⟩

end GaltonUpperBound

end Papers.arxiv_2212_02631
