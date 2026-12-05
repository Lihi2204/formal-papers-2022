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

public import Papers.arxiv_2206_13472.SampleComplexity
public import Papers.arxiv_2206_13472.SampleComplexityCost
public import Papers.arxiv_2206_13472.SampleComplexityMap
public import Papers.arxiv_2206_13472.TransferLearning

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Intended-Domain Joint Non-Vacuity Witnesses for `arxiv-2206.13472`

Constructs a single concrete, non-degenerate, non-collinear two-dimensional setup (`d = 2`,
`n = 2`, `η = 1`) satisfying all hypotheses of Theorems 1–7 simultaneously: discrete 2-point
marginals `witnessMu`, `witnessNu` inside the closed `1 / 2`-ball, product sample spaces
`witnessSampleLaw` and `witnessTransferSampleLaw`, a non-constant binary Markov kernel
`witnessKernel` satisfying `IsMammenTsybakov` (`α = 1`, `C₀ = 8 * Real.exp 5`), a non-constant
`L^∞` test function `witnessTestFun`, and explicit Theorem 1–7 instantiations.

## Main declarations

* `witnessX0`, `witnessX1`, `witnessY0`, `witnessY1`, `witnessMu`, `witnessNu`,
  `witnessX0_ne_witnessX1`, `witnessY0_ne_witnessY1`, `witnessMu_ne_witnessNu`,
  `ae_norm_witnessMu_le`, `ae_norm_witnessNu_le`.
* `WitnessSampleOmega`, `witnessSampleLaw`, `witnessSampleX`, `witnessSampleY`,
  `measurable_witnessSampleX`, `measurable_witnessSampleY`, `map_witnessSampleX`,
  `map_witnessSampleY`, `iIndepFun_witnessSampleX`, `iIndepFun_witnessSampleY`,
  `indepFun_witnessSampleX_witnessSampleY`.
* `witnessLabelOne`, `witnessLabelHalf`, `witnessKernel`, `witnessKernel_nonconstant`,
  `witnessTransferLaw`, `ae_binary_witnessTransferLaw`, `popTransferReg_witnessKernel_eq`,
  `one_eighth_exp_neg_five_le_abs_popTransferReg_sub_half`, `isMammenTsybakov_witness`,
  `WitnessTransferOmega`, `witnessTransferSampleLaw`, `witnessTrX`, `witnessTrYA`,
  `measurable_witnessTrX`, `measurable_witnessTrYA`, `map_witnessTrX`, `map_witnessTrYA`,
  `iIndepFun_witnessTrX`, `iIndepFun_witnessTrYA`, `indepFun_witnessTrX_witnessTrYA`.
* `witnessTestFun`, `measurable_witnessTestFun`, `witnessTestFun_nonconstant`,
  `eLpNorm_witnessTestFun_ne_top`.
* `witness_thm1_duality_and_empirical`, `witness_thm2_cost`, `witness_thm3_map`,
  `witness_thm4_density`, `witness_thm5_coupling`, `witness_thm6_transfer_regression`,
  `witness_thm7_transfer_classification`.

## Source correspondence

Instantiates `main.tex` (`\label{thm:entropic_ot_main}`,
`\label{thm:sample_complexity_cost}`, `\label{thm:sample_complexity_map}`,
`\label{thm:sample_complexity_density}`, `\label{thm:main_conv}`,
`\label{thm:sample_complexity_npls}`, `\label{thm:classif}`).

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Finset Filter
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2206_13472

/-! ### 1. Concrete 2D Marginals inside the Closed `1 / 2`-Ball -/

/-- First support point `(1 / 4, 0)` of `witnessMu` in `EuclideanSpace ℝ (Fin 2)`. -/
def witnessX0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]

/-- Second support point `(-1 / 4, 0)` of `witnessMu` in `EuclideanSpace ℝ (Fin 2)`. -/
def witnessX1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 4, 0]

/-- First support point `(1 / 4, 1 / 4)` of `witnessNu` in `EuclideanSpace ℝ (Fin 2)`. -/
def witnessY0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]

/-- Second support point `(-1 / 4, -1 / 4)` of `witnessNu` in `EuclideanSpace ℝ (Fin 2)`. -/
def witnessY1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 4, -1 / 4]

/-- Uniform two-point source distribution `(1 / 2) δ_{x₀} + (1 / 2) δ_{x₁}` on `ℝ²`. -/
def witnessMu : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac witnessX0 + (1 / 2 : ℝ≥0∞) • Measure.dirac witnessX1

/-- Uniform two-point target distribution `(1 / 2) δ_{y₀} + (1 / 2) δ_{y₁}` on `ℝ²`. -/
def witnessNu : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac witnessY0 + (1 / 2 : ℝ≥0∞) • Measure.dirac witnessY1

private lemma isProbabilityMeasure_two_point {E : Type*} [MeasurableSpace E]
    (a b : ℝ≥0∞) (hab : a + b = 1) (x y : E) :
    IsProbabilityMeasure (a • Measure.dirac x + b • Measure.dirac y) :=
  ⟨by simpa using hab⟩

/-- `witnessMu` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance isProbabilityMeasure_witnessMu : IsProbabilityMeasure witnessMu :=
  isProbabilityMeasure_two_point (1 / 2) (1 / 2) (by simpa using ENNReal.add_halves 1) _ _

/-- `witnessNu` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance isProbabilityMeasure_witnessNu : IsProbabilityMeasure witnessNu :=
  isProbabilityMeasure_two_point (1 / 2) (1 / 2) (by simpa using ENNReal.add_halves 1) _ _

/-- The two support points of `witnessMu` are distinct. -/
theorem witnessX0_ne_witnessX1 : witnessX0 ≠ witnessX1 := by
  intro h; have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  norm_num [witnessX0, witnessX1] at h0

/-- The two support points of `witnessNu` are distinct. -/
theorem witnessY0_ne_witnessY1 : witnessY0 ≠ witnessY1 := by
  intro h; have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  norm_num [witnessY0, witnessY1] at h0

/-- `witnessMu` and `witnessNu` have distinct supports (`witnessY0` has zero `witnessMu`-mass). -/
theorem witnessMu_ne_witnessNu : witnessMu ≠ witnessNu := by
  intro h
  have h0 : witnessX0 ≠ witnessY0 := fun hxy ↦ by
    have h' := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hxy
    norm_num [witnessX0, witnessY0] at h'
  have h1 : witnessX1 ≠ witnessY0 := fun hxy ↦ by
    have h' := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hxy
    norm_num [witnessX1, witnessY0] at h'
  have hzero : witnessMu {witnessY0} = 0 := by simp [witnessMu, h0, h1]
  have hpos : (0 : ℝ≥0∞) < witnessNu {witnessY0} := by simp [witnessNu]
  rw [← h, hzero] at hpos; exact lt_irrefl _ hpos

private lemma norm_toLp_fin2_le_half {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≤ 1 / 4) :
    ‖WithLp.toLp 2 ![a, b]‖ ≤ 1 / 2 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  linarith

private lemma norm_witnessX0_le : ‖witnessX0‖ ≤ 1 / 2 := norm_toLp_fin2_le_half (by norm_num)
private lemma norm_witnessY0_le : ‖witnessY0‖ ≤ 1 / 2 := norm_toLp_fin2_le_half (by norm_num)

private lemma ae_two_point {E : Type*} [MeasurableSpace E] (a b : ℝ≥0∞) {x y : E}
    {P : E → Prop} (hP : MeasurableSet {z | P z}) (hx : P x) (hy : P y) :
    ∀ᵐ z ∂(a • Measure.dirac x + b • Measure.dirac y), P z := by
  rw [ae_iff, add_apply, smul_apply, smul_apply]
  have h1 : Measure.dirac x {z | ¬ P z} = 0 := by rw [← ae_iff]; exact (ae_dirac_iff hP).2 hx
  have h2 : Measure.dirac y {z | ¬ P z} = 0 := by rw [← ae_iff]; exact (ae_dirac_iff hP).2 hy
  simp [h1, h2]

/-- `witnessMu` is supported inside the closed `1 / 2`-ball. -/
theorem ae_norm_witnessMu_le : ∀ᵐ x ∂witnessMu, ‖x‖ ≤ 1 / 2 :=
  ae_two_point (1 / 2) (1 / 2) (measurableSet_le continuous_norm.measurable measurable_const)
    norm_witnessX0_le (norm_toLp_fin2_le_half (by norm_num))

/-- `witnessNu` is supported inside the closed `1 / 2`-ball. -/
theorem ae_norm_witnessNu_le : ∀ᵐ y ∂witnessNu, ‖y‖ ≤ 1 / 2 :=
  ae_two_point (1 / 2) (1 / 2) (measurableSet_le continuous_norm.measurable measurable_const)
    norm_witnessY0_le (norm_toLp_fin2_le_half (by norm_num))

private lemma integral_two_point {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (x y : E) (f : E → ℝ) :
    ∫ z, f z ∂(a • Measure.dirac x + b • Measure.dirac y) = a.toReal * f x + b.toReal * f y := by
  have hi0 : Integrable f (a • Measure.dirac x) := (integrable_dirac (by simp)).smul_measure ha
  have hi1 : Integrable f (b • Measure.dirac y) := (integrable_dirac (by simp)).smul_measure hb
  rw [integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]

/-! ### 2. Product Sample-Space Infrastructure and Unlabeled Witness Space -/

private lemma prod_pi_sample_props {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    let P : Measure ((Fin n → α) × (Fin n → β)) :=
      (Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)
    (∀ i : Fin n, Measurable (fun ω : (Fin n → α) × (Fin n → β) ↦ ω.1 i)) ∧
    (∀ j : Fin n, Measurable (fun ω : (Fin n → α) × (Fin n → β) ↦ ω.2 j)) ∧
    (∀ i : Fin n, P.map (fun ω ↦ ω.1 i) = μ) ∧
    (∀ j : Fin n, P.map (fun ω ↦ ω.2 j) = ν) ∧
    iIndepFun (fun i (ω : (Fin n → α) × (Fin n → β)) ↦ ω.1 i) P ∧
    iIndepFun (fun j (ω : (Fin n → α) × (Fin n → β)) ↦ ω.2 j) P ∧
    IndepFun (fun ω : (Fin n → α) × (Fin n → β) ↦ ω.1)
      (fun ω : (Fin n → α) × (Fin n → β) ↦ ω.2) P := by
  intro P
  have hXm : ∀ i : Fin n, Measurable (fun ω : (Fin n → α) × (Fin n → β) ↦ ω.1 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hYm : ∀ j : Fin n, Measurable (fun ω : (Fin n → α) × (Fin n → β) ↦ ω.2 j) :=
    fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hfst : P.map Prod.fst = Measure.pi fun _ : Fin n ↦ μ := by simp [P, Measure.map_fst_prod]
  have hsnd : P.map Prod.snd = Measure.pi fun _ : Fin n ↦ ν := by simp [P, Measure.map_snd_prod]
  have hXmap : ∀ i : Fin n, P.map (fun ω ↦ ω.1 i) = μ := fun i ↦ by
    rw [show (fun ω : (Fin n → α) × (Fin n → β) ↦ ω.1 i) = Function.eval i ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply i) measurable_fst, hfst]
    exact (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
  have hYmap : ∀ j : Fin n, P.map (fun ω ↦ ω.2 j) = ν := fun j ↦ by
    rw [show (fun ω : (Fin n → α) × (Fin n → β) ↦ ω.2 j) = Function.eval j ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply j) measurable_snd, hsnd]
    exact (measurePreserving_eval (fun _ : Fin n ↦ ν) j).map_eq
  refine ⟨hXm, hYm, hXmap, hYmap,
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hXm i).aemeasurable)).mpr
      (by simpa [hXmap] using hfst),
    (iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hYm j).aemeasurable)).mpr
      (by simpa [hYmap] using hsnd),
    indepFun_prod measurable_id measurable_id⟩

/-- Product sample space `(ℝ²)² × (ℝ²)²` for the `n = 2` unlabeled Theorems 2–5. -/
abbrev WitnessSampleOmega : Type :=
  (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → EuclideanSpace ℝ (Fin 2))

/-- Independent product sample law `(witnessMu^⊗2) ⊗ (witnessNu^⊗2)` on `WitnessSampleOmega`. -/
def witnessSampleLaw : Measure WitnessSampleOmega :=
  (Measure.pi fun _ : Fin 2 ↦ witnessMu).prod (Measure.pi fun _ : Fin 2 ↦ witnessNu)

/-- Source coordinate sample random variables `X₀, X₁` on `WitnessSampleOmega`. -/
def witnessSampleX (i : Fin 2) (ω : WitnessSampleOmega) : EuclideanSpace ℝ (Fin 2) := ω.1 i

/-- Target coordinate sample random variables `Y₀, Y₁` on `WitnessSampleOmega`. -/
def witnessSampleY (j : Fin 2) (ω : WitnessSampleOmega) : EuclideanSpace ℝ (Fin 2) := ω.2 j

/-- `witnessSampleLaw` is a probability measure. -/
instance isProbabilityMeasure_witnessSampleLaw : IsProbabilityMeasure witnessSampleLaw := by
  rw [witnessSampleLaw]; infer_instance

/-- Measurability of `witnessSampleX i`. -/
theorem measurable_witnessSampleX (i : Fin 2) : Measurable (witnessSampleX i) :=
  (prod_pi_sample_props witnessMu witnessNu 2).1 i

/-- Measurability of `witnessSampleY j`. -/
theorem measurable_witnessSampleY (j : Fin 2) : Measurable (witnessSampleY j) :=
  (prod_pi_sample_props witnessMu witnessNu 2).2.1 j

/-- Each `witnessSampleX i` has marginal distribution `witnessMu`. -/
theorem map_witnessSampleX (i : Fin 2) : witnessSampleLaw.map (witnessSampleX i) = witnessMu :=
  (prod_pi_sample_props witnessMu witnessNu 2).2.2.1 i

/-- Each `witnessSampleY j` has marginal distribution `witnessNu`. -/
theorem map_witnessSampleY (j : Fin 2) : witnessSampleLaw.map (witnessSampleY j) = witnessNu :=
  (prod_pi_sample_props witnessMu witnessNu 2).2.2.2.1 j

/-- Mutual independence of `(witnessSampleX 0, witnessSampleX 1)` under `witnessSampleLaw`. -/
theorem iIndepFun_witnessSampleX : iIndepFun witnessSampleX witnessSampleLaw :=
  (prod_pi_sample_props witnessMu witnessNu 2).2.2.2.2.1

/-- Mutual independence of `(witnessSampleY 0, witnessSampleY 1)` under `witnessSampleLaw`. -/
theorem iIndepFun_witnessSampleY : iIndepFun witnessSampleY witnessSampleLaw :=
  (prod_pi_sample_props witnessMu witnessNu 2).2.2.2.2.2.1

/-- Mutual independence of the `X`-tuple and `Y`-tuple under `witnessSampleLaw`. -/
theorem indepFun_witnessSampleX_witnessSampleY :
    IndepFun (fun ω i ↦ witnessSampleX i ω) (fun ω j ↦ witnessSampleY j ω) witnessSampleLaw :=
  (prod_pi_sample_props witnessMu witnessNu 2).2.2.2.2.2.2

/-! ### 3. Binary Label Kernel, Mammen–Tsybakov Margin, and Transfer Sample Space -/

/-- Asymmetric binary label law `(3 / 4) δ₁ + (1 / 4) δ₀` on `ℝ`. -/
def witnessLabelOne : Measure ℝ :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ)

/-- Symmetric binary label law `(1 / 2) δ₁ + (1 / 2) δ₀` on `ℝ`. -/
def witnessLabelHalf : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)

/-- `witnessLabelOne` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_witnessLabelOne : IsProbabilityMeasure witnessLabelOne :=
  isProbabilityMeasure_two_point (3 / 4) (1 / 4) (by
    rw [← ENNReal.toReal_eq_one_iff,
      ENNReal.toReal_add (ENNReal.div_ne_top (by norm_num) (by norm_num))
        (ENNReal.div_ne_top (by norm_num) (by norm_num))]
    norm_num) (1 : ℝ) (0 : ℝ)

/-- `witnessLabelHalf` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_witnessLabelHalf : IsProbabilityMeasure witnessLabelHalf :=
  isProbabilityMeasure_two_point (1 / 2) (1 / 2) (by simpa using ENNReal.add_halves 1) _ _

/-- Non-constant, non-deterministic binary Markov kernel on `EuclideanSpace ℝ (Fin 2)`:
`witnessLabelOne` when `0 < y₀` and `witnessLabelHalf` otherwise. -/
def witnessKernel : Kernel (EuclideanSpace ℝ (Fin 2)) ℝ :=
  Kernel.piecewise (s := {y : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < y 0})
    (measurableSet_lt measurable_const (EuclideanSpace.proj 0).continuous.measurable)
    (Kernel.const _ witnessLabelOne) (Kernel.const _ witnessLabelHalf)

/-- `witnessKernel` is a Markov kernel. -/
instance isMarkovKernel_witnessKernel : IsMarkovKernel witnessKernel := by
  rw [witnessKernel]; infer_instance

/-- `witnessKernel` takes distinct conditional label laws on `witnessY0` and `witnessY1`. -/
theorem witnessKernel_nonconstant : witnessKernel witnessY0 ≠ witnessKernel witnessY1 := by
  have hy0 : (0 : ℝ) < witnessY0 0 := by simp [witnessY0]
  have hy1 : ¬ (0 : ℝ) < witnessY1 0 := by simp [witnessY1]
  intro h
  have hval := congr_arg (fun m : Measure ℝ ↦ m {(1 : ℝ)}) h
  simp only [witnessKernel, Kernel.piecewise_apply, Set.mem_ofPred_eq, hy0, hy1, ↓reduceIte,
    Kernel.const_apply, witnessLabelOne, witnessLabelHalf, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.singleton _), Set.indicator_of_mem (Set.mem_singleton _),
    Set.indicator_of_notMem (by norm_num : (0 : ℝ) ∉ ({(1 : ℝ)} : Set ℝ)),
    mul_zero, add_zero] at hval
  have hto := congr_arg ENNReal.toReal hval
  norm_num [ENNReal.toReal_div] at hto

/-- Joint transfer distribution `transferJointLaw 1 witnessMu witnessNu witnessKernel`. -/
def witnessTransferLaw :
    Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) :=
  transferJointLaw 1 witnessMu witnessNu witnessKernel

/-- `witnessTransferLaw` is a probability measure. -/
instance isProbabilityMeasure_witnessTransferLaw : IsProbabilityMeasure witnessTransferLaw :=
  isProbabilityMeasure_transferJointLaw zero_lt_one ae_norm_witnessMu_le ae_norm_witnessNu_le
    witnessKernel

/-- Labels under `witnessTransferLaw` are a.s. binary in `{0, 1}`. -/
theorem ae_binary_witnessTransferLaw : ∀ᵐ z ∂witnessTransferLaw, z.2.2 = 0 ∨ z.2.2 = 1 := by
  let S : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {p | p.2 = 0 ∨ p.2 = 1}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun measurable_snd measurable_const).union
      (measurableSet_eq_fun measurable_snd measurable_const)
  rw [ae_iff]
  change witnessTransferLaw {z | ¬ (z.2.2 = 0 ∨ z.2.2 = 1)} = 0
  have hpre : (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.2) ⁻¹' Sᶜ =
      {z | ¬ (z.2.2 = 0 ∨ z.2.2 = 1)} := rfl
  rw [← hpre, ← Measure.map_apply measurable_snd hS.compl, witnessTransferLaw,
    transferJointLaw_map_snd zero_lt_one ae_norm_witnessMu_le ae_norm_witnessNu_le witnessKernel,
    Measure.compProd_apply hS.compl]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.zero_apply]
  rw [show Prod.mk y ⁻¹' Sᶜ = {r : ℝ | ¬ (r = 0 ∨ r = 1)} from rfl, ← ae_iff]
  by_cases hy : (0 : ℝ) < y 0
  · simp [witnessKernel, Kernel.piecewise_apply, hy, witnessLabelOne]
  · simp [witnessKernel, Kernel.piecewise_apply, hy, witnessLabelHalf]

/-- Exact closed-form evaluation of `popTransferReg` for `witnessKernel`:
`h_⋆(x) = 1 / 2 + (1 / 8) * p_⋆(x, y₀)`. -/
theorem popTransferReg_witnessKernel_eq (x : EuclideanSpace ℝ (Fin 2)) :
    popTransferReg 1 witnessMu witnessNu witnessTransferLaw x =
      1 / 2 + (1 / 8 : ℝ) * popDensity 1 witnessMu witnessNu x witnessY0 := by
  rw [popTransferReg_def]
  let g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun ya ↦ ya.2 * popDensity 1 witnessMu witnessNu x ya.1
  have hg_meas : Measurable g := measurable_snd.mul
    ((measurable_popDensity 1 witnessMu witnessNu).comp (measurable_const.prodMk measurable_fst))
  have hsnd_eq : witnessTransferLaw.map Prod.snd = witnessNu.compProd witnessKernel :=
    transferJointLaw_map_snd zero_lt_one ae_norm_witnessMu_le ae_norm_witnessNu_le witnessKernel
  have hA_ae : ∀ᵐ ya ∂witnessNu.compProd witnessKernel, |ya.2| ≤ 1 := by
    rw [← hsnd_eq]
    have hm : MeasurableSet {ya : EuclideanSpace ℝ (Fin 2) × ℝ | ya.2 = 0 ∨ ya.2 = 1} :=
      (measurableSet_eq_fun measurable_snd measurable_const).union
        (measurableSet_eq_fun measurable_snd measurable_const)
    exact ((ae_map_iff measurable_snd.aemeasurable hm).mpr ae_binary_witnessTransferLaw).mono
      fun _ hya ↦ by rcases hya with h | h <;> simp [h]
  have hy_ae : ∀ᵐ ya ∂witnessNu.compProd witnessKernel, ya.1 = witnessY0 ∨ ya.1 = witnessY1 := by
    have hm : MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | y = witnessY0 ∨ y = witnessY1} :=
      (measurableSet_eq_fun measurable_id measurable_const).union
        (measurableSet_eq_fun measurable_id measurable_const)
    refine (ae_map_iff measurable_fst.aemeasurable hm).mp ?_
    rw [show (witnessNu.compProd witnessKernel).map Prod.fst = witnessNu from
      Measure.fst_compProd _ _]
    exact ae_two_point (1 / 2) (1 / 2) hm (Or.inl rfl) (Or.inr rfl)
  have hg_int : Integrable g (witnessNu.compProd witnessKernel) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable
      (max (popDensity 1 witnessMu witnessNu x witnessY0)
        (popDensity 1 witnessMu witnessNu x witnessY1)) ?_
    filter_upwards [hA_ae, hy_ae] with ya hA hya
    dsimp only [g]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (popDensity_nonneg _ _ _ _ _)]
    refine (mul_le_of_le_one_left (popDensity_nonneg _ _ _ _ _) hA).trans ?_
    rcases hya with h | h <;> rw [h] <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hmap : ∫ z, z.2.2 * popDensity 1 witnessMu witnessNu x z.2.1 ∂witnessTransferLaw =
      ∫ ya, g ya ∂(witnessTransferLaw.map Prod.snd) :=
    (integral_map measurable_snd.aemeasurable
      (by rw [hsnd_eq]; exact hg_int.aestronglyMeasurable)).symm
  rw [hmap, hsnd_eq, Measure.integral_compProd hg_int]
  have hnu_int (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
      ∫ y, f y ∂witnessNu = (1 / 2 : ℝ) * f witnessY0 + (1 / 2 : ℝ) * f witnessY1 := by
    simpa [witnessNu] using integral_two_point (1 / 2) (1 / 2) (by norm_num) (by norm_num) _ _ f
  have hrow := popDensity_row_integral_eq_one zero_lt_one witnessMu witnessNu x
  rw [hnu_int] at hrow
  have hinner (y : EuclideanSpace ℝ (Fin 2)) : (∫ a, g (y, a) ∂witnessKernel y) =
      (∫ a, a ∂witnessKernel y) * popDensity 1 witnessMu witnessNu x y := by
    dsimp only [g]; exact integral_mul_const _ _
  simp_rw [hinner]; rw [hnu_int]
  have hk0 : witnessKernel witnessY0 = witnessLabelOne := by
    simp [witnessKernel, Kernel.piecewise_apply, show (0 : ℝ) < witnessY0 0 by simp [witnessY0]]
  have hk1 : witnessKernel witnessY1 = witnessLabelHalf := by
    simp [witnessKernel, Kernel.piecewise_apply, show ¬ (0 : ℝ) < witnessY1 0 by simp [witnessY1]]
  have hl1 : ∫ a, a ∂witnessLabelOne = 3 / 4 := by
    rw [witnessLabelOne, integral_two_point _ _
      (ENNReal.div_ne_top (by norm_num) (by norm_num))
      (ENNReal.div_ne_top (by norm_num) (by norm_num))]
    norm_num [ENNReal.toReal_div]
  have hl0 : ∫ a, a ∂witnessLabelHalf = 1 / 2 := by
    rw [witnessLabelHalf, integral_two_point _ _ (by norm_num) (by norm_num)]; norm_num
  rw [hk0, hk1, hl1, hl0]; linarith

/-- Uniform positive margin lower bound `|h_⋆(x) - 1 / 2| ≥ (1 / 8) * exp (-5)` on the
closed `1 / 2`-ball. -/
theorem one_eighth_exp_neg_five_le_abs_popTransferReg_sub_half
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 1 / 2) :
    (1 / 8 : ℝ) * Real.exp (-5) ≤
      |popTransferReg 1 witnessMu witnessNu witnessTransferLaw x - 1 / 2| := by
  have hp : Real.exp (-5) ≤ popDensity 1 witnessMu witnessNu x witnessY0 := by
    simpa using exp_neg_five_eta_le_popDensity (η := 1) zero_lt_one witnessMu witnessNu
      hx norm_witnessY0_le
  rw [popTransferReg_witnessKernel_eq]
  have hpos : 0 ≤ (1 / 8 : ℝ) * popDensity 1 witnessMu witnessNu x witnessY0 := by
    have := popDensity_nonneg 1 witnessMu witnessNu x witnessY0; positivity
  rw [show (1 / 2 + (1 / 8 : ℝ) * popDensity 1 witnessMu witnessNu x witnessY0 - 1 / 2) =
    (1 / 8 : ℝ) * popDensity 1 witnessMu witnessNu x witnessY0 by ring, abs_of_nonneg hpos]
  linarith

/-- `popTransferReg 1 witnessMu witnessNu witnessTransferLaw` satisfies the Mammen–Tsybakov margin
condition under `witnessMu` with exponent `α = 1` and constant `C₀ = 8 * Real.exp 5`. -/
theorem isMammenTsybakov_witness :
    IsMammenTsybakov witnessMu (popTransferReg 1 witnessMu witnessNu witnessTransferLaw)
      1 (8 * Real.exp 5) := by
  refine ⟨zero_lt_one, by positivity, fun ε ⟨_, _⟩ ↦ ?_⟩
  let d : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ |popTransferReg 1 witnessMu witnessNu witnessTransferLaw x - 1 / 2|
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < d x ∧ d x ≤ ε}
  by_cases hlt : ε < (1 / 8 : ℝ) * Real.exp (-5)
  · have hx0 : witnessX0 ∉ S := fun hx ↦ not_le_of_gt (hx.2.trans_lt hlt)
      (one_eighth_exp_neg_five_le_abs_popTransferReg_sub_half norm_witnessX0_le)
    have hx1 : witnessX1 ∉ S := fun hx ↦ not_le_of_gt (hx.2.trans_lt hlt)
      (one_eighth_exp_neg_five_le_abs_popTransferReg_sub_half
        (norm_toLp_fin2_le_half (by norm_num)))
    have hd : Measurable d := continuous_abs.measurable.comp
      ((measurable_popTransferReg 1 witnessMu witnessNu witnessTransferLaw).sub measurable_const)
    have hS : MeasurableSet S :=
      (measurableSet_lt measurable_const hd).inter (measurableSet_le hd measurable_const)
    have hzero : witnessMu S = 0 := by
      simp [witnessMu, add_apply, smul_apply, Measure.dirac_apply' _ hS,
        Set.indicator_of_notMem hx0, Set.indicator_of_notMem hx1]
    rw [hzero, ENNReal.toReal_zero]; positivity
  · have hge : (1 / 8 : ℝ) * Real.exp (-5) ≤ ε := le_of_not_gt hlt
    have hm_le : (witnessMu S).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono (measure_ne_top witnessMu Set.univ)
        (measure_mono (Set.subset_univ S))
    have hexp : (8 * Real.exp 5) * ((1 / 8 : ℝ) * Real.exp (-5)) = 1 := by
      rw [mul_mul_mul_comm, ← Real.exp_add]; norm_num
    exact hm_le.trans (by rw [Real.rpow_one, ← hexp]; gcongr)

/-- Product sample space `(ℝ²)² × (ℝ² × ℝ)²` for Theorems 6–7 with `n = 2`. -/
abbrev WitnessTransferOmega : Type :=
  (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → EuclideanSpace ℝ (Fin 2) × ℝ)

/-- Independent product sample law for Theorems 6–7. -/
def witnessTransferSampleLaw : Measure WitnessTransferOmega :=
  (Measure.pi fun _ : Fin 2 ↦ witnessMu).prod
    (Measure.pi fun _ : Fin 2 ↦ witnessTransferLaw.map Prod.snd)

/-- Source coordinate sample random variables `X₀, X₁` on `WitnessTransferOmega`. -/
def witnessTrX (i : Fin 2) (ω₀ : WitnessTransferOmega) : EuclideanSpace ℝ (Fin 2) := ω₀.1 i

/-- Labeled target coordinate sample random variables `(Y₀, A₀), (Y₁, A₁)` on
`WitnessTransferOmega`. -/
def witnessTrYA (j : Fin 2) (ω₀ : WitnessTransferOmega) : EuclideanSpace ℝ (Fin 2) × ℝ := ω₀.2 j

/-- `witnessTransferSampleLaw` is a probability measure. -/
instance isProbabilityMeasure_witnessTransferSampleLaw :
    IsProbabilityMeasure witnessTransferSampleLaw := by
  rw [witnessTransferSampleLaw]; infer_instance

/-- Measurability of `witnessTrX i`. -/
theorem measurable_witnessTrX (i : Fin 2) : Measurable (witnessTrX i) :=
  (prod_pi_sample_props witnessMu (witnessTransferLaw.map Prod.snd) 2).1 i

/-- Measurability of `witnessTrYA j`. -/
theorem measurable_witnessTrYA (j : Fin 2) : Measurable (witnessTrYA j) :=
  (prod_pi_sample_props witnessMu (witnessTransferLaw.map Prod.snd) 2).2.1 j

/-- Each `witnessTrX i` has marginal distribution `witnessMu`. -/
theorem map_witnessTrX (i : Fin 2) : witnessTransferSampleLaw.map (witnessTrX i) = witnessMu :=
  (prod_pi_sample_props witnessMu (witnessTransferLaw.map Prod.snd) 2).2.2.1 i

/-- Each `witnessTrYA j` has marginal distribution `witnessTransferLaw.map Prod.snd`. -/
theorem map_witnessTrYA (j : Fin 2) :
    witnessTransferSampleLaw.map (witnessTrYA j) = witnessTransferLaw.map Prod.snd :=
  (prod_pi_sample_props witnessMu (witnessTransferLaw.map Prod.snd) 2).2.2.2.1 j

/-- Mutual independence of `(witnessTrX 0, witnessTrX 1)` under `witnessTransferSampleLaw`. -/
theorem iIndepFun_witnessTrX : iIndepFun witnessTrX witnessTransferSampleLaw :=
  (prod_pi_sample_props witnessMu (witnessTransferLaw.map Prod.snd) 2).2.2.2.2.1

/-- Mutual independence of `(witnessTrYA 0, witnessTrYA 1)` under `witnessTransferSampleLaw`. -/
theorem iIndepFun_witnessTrYA : iIndepFun witnessTrYA witnessTransferSampleLaw :=
  (prod_pi_sample_props witnessMu (witnessTransferLaw.map Prod.snd) 2).2.2.2.2.2.1

/-- Mutual independence of the `X`-tuple and `(Y, A)`-tuple under `witnessTransferSampleLaw`. -/
theorem indepFun_witnessTrX_witnessTrYA :
    IndepFun (fun ω₀ i ↦ witnessTrX i ω₀) (fun ω₀ j ↦ witnessTrYA j ω₀)
      witnessTransferSampleLaw :=
  (prod_pi_sample_props witnessMu (witnessTransferLaw.map Prod.snd) 2).2.2.2.2.2.2

/-! ### 4. Bounded Non-Constant Test Function for Theorem 5 -/

/-- Non-constant bounded test function `φ(x, y) = ‖x - y‖ ^ 2` for Theorem 5. -/
def witnessTestFun (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖z.1 - z.2‖ ^ 2

/-- Measurability of `witnessTestFun`. -/
@[fun_prop] theorem measurable_witnessTestFun : Measurable witnessTestFun :=
  ((continuous_fst.sub continuous_snd).norm.pow 2).measurable

/-- `witnessTestFun` is non-constant on the support of `witnessMu.prod witnessNu`. -/
theorem witnessTestFun_nonconstant :
    witnessTestFun (witnessX0, witnessY0) ≠ witnessTestFun (witnessX0, witnessY1) := by
  have h1 : witnessTestFun (witnessX0, witnessY0) = 1 / 16 := by
    rw [witnessTestFun, EuclideanSpace.norm_sq_eq]; simp [witnessX0, witnessY0, Fin.sum_univ_two]
    norm_num
  have h2 : witnessTestFun (witnessX0, witnessY1) = 5 / 16 := by
    rw [witnessTestFun, EuclideanSpace.norm_sq_eq]; simp [witnessX0, witnessY1, Fin.sum_univ_two]
    norm_num
  rw [h1, h2]; norm_num

/-- `witnessTestFun` is `L^∞`-bounded under `witnessMu.prod witnessNu`. -/
theorem eLpNorm_witnessTestFun_ne_top :
    eLpNorm witnessTestFun ⊤ (witnessMu.prod witnessNu) ≠ ⊤ := by
  have hae : ∀ᵐ z ∂witnessMu.prod witnessNu, ‖witnessTestFun z‖ ≤ 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_norm_witnessMu_le,
      Measure.quasiMeasurePreserving_snd.ae ae_norm_witnessNu_le] with z hx hy
    rw [witnessTestFun, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) ((norm_sub_le z.1 z.2).trans (by linarith))
  have hle : eLpNorm witnessTestFun ⊤ (witnessMu.prod witnessNu) ≤ ENNReal.ofReal 1 := by
    simpa using eLpNorm_le_of_ae_bound measurable_witnessTestFun.aestronglyMeasurable hae
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

/-! ### 5. Joint Non-Vacuity Theorems for Theorems 1–7 -/

/-- **Theorem 1 & Empirical Dual Witness**: strong duality, dual attainment, uniqueness up to
constant shift, uniform density bounds, and empirical `n = 2` dual optimality all hold
simultaneously on `(witnessMu, witnessNu, η = 1)`. -/
theorem witness_thm1_duality_and_empirical :
    (∃! π, TauCeti.IsCoupling π witnessMu witnessNu ∧
      ∫⁻ z, quadCost 2 z ∂π + (tempOfEta 1 : ℝ≥0∞) * klDiv π (witnessMu.prod witnessNu) =
        TauCeti.entropicTransportCost (quadCost 2) (tempOfEta 1) witnessMu witnessNu) ∧
    IsGreatest {r : ℝ | ∃ (f g : EuclideanSpace ℝ (Fin 2) → ℝ), Integrable f witnessMu ∧
      Integrable g witnessNu ∧ Integrable (fun z ↦ gibbsDensity 1 f g z.1 z.2)
        (witnessMu.prod witnessNu) ∧ entropicDualObj 1 witnessMu witnessNu f g = r}
      (entropicCost 1 witnessMu witnessNu) ∧
    (∀ {f f' g g' : EuclideanSpace ℝ (Fin 2) → ℝ},
      Integrable f witnessMu → Integrable g witnessNu →
      Integrable (fun z ↦ gibbsDensity 1 f g z.1 z.2) (witnessMu.prod witnessNu) →
      entropicDualObj 1 witnessMu witnessNu f g = entropicCost 1 witnessMu witnessNu →
      Integrable f' witnessMu → Integrable g' witnessNu →
      Integrable (fun z ↦ gibbsDensity 1 f' g' z.1 z.2) (witnessMu.prod witnessNu) →
      entropicDualObj 1 witnessMu witnessNu f' g' = entropicCost 1 witnessMu witnessNu →
      ∃ c : ℝ, f =ᵐ[witnessMu] (fun x ↦ f' x + c) ∧
        g =ᵐ[witnessNu] (fun y ↦ g' y - c)) ∧
    (Real.exp (-5) ≤ popDensity 1 witnessMu witnessNu witnessX0 witnessY0 ∧
      popDensity 1 witnessMu witnessNu witnessX0 witnessY0 ≤ Real.exp 5 ∧
      ∫ y, popDensity 1 witnessMu witnessNu witnessX0 y ∂witnessNu = 1) ∧
    (let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then witnessX0 else witnessX1
     let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦ if j = 0 then witnessY0 else witnessY1
     TauCeti.IsCoupling (empOptimalCoupling 1 x y) (empMeasure x) (empMeasure y) ∧
     (2 : ℝ)⁻¹ * ∑ j : Fin 2, empDensity 1 x y witnessX0 (y j) = 1 ∧
     empDualPotentialF 1 x y (x 0) = empPotVecF 1 x y 0) := by
  have hsupp : ∃ R : ℝ, 0 ≤ R ∧ (∀ᵐ x ∂witnessMu, ‖x‖ ≤ R) ∧ (∀ᵐ y ∂witnessNu, ‖y‖ ≤ R) :=
    ⟨1 / 2, by norm_num, ae_norm_witnessMu_le, ae_norm_witnessNu_le⟩
  refine ⟨existsUnique_optimalCoupling_quadCost hsupp zero_lt_one,
    isGreatest_entropicDualObj hsupp zero_lt_one,
    fun hf hg hexp h hf' hg' hexp' h' ↦
      exists_ae_eq_add_const_of_entropicDualObj_eq hsupp zero_lt_one hf hg hexp h hf' hg' hexp' h',
    ⟨?_, ?_, popDensity_row_integral_eq_one zero_lt_one witnessMu witnessNu witnessX0⟩, ?_⟩
  · simpa using exp_neg_five_eta_le_popDensity (η := 1) zero_lt_one witnessMu witnessNu
      norm_witnessX0_le norm_witnessY0_le
  · simpa using popDensity_le_exp_five_eta (η := 1) zero_lt_one ae_norm_witnessMu_le
      ae_norm_witnessNu_le norm_witnessX0_le
  · dsimp only
    exact ⟨empOptimalCoupling_isCoupling (by decide : 0 < 2) zero_lt_one _ _,
      empDensity_row_avg_eq_one (by decide : 0 < 2) zero_lt_one _ _ witnessX0,
      empDualPotentialF_apply_sample 1 _ _ 0⟩

private lemma apply_witnessSample {P : Prop}
    (h : 0 < (2 : ℕ) → (∀ᵐ x ∂witnessMu, ‖x‖ ≤ 1 / 2) → (∀ᵐ y ∂witnessNu, ‖y‖ ≤ 1 / 2) →
      (∀ i, Measurable (witnessSampleX i)) → (∀ j, Measurable (witnessSampleY j)) →
      (∀ i, witnessSampleLaw.map (witnessSampleX i) = witnessMu) →
      (∀ j, witnessSampleLaw.map (witnessSampleY j) = witnessNu) →
      iIndepFun witnessSampleX witnessSampleLaw → iIndepFun witnessSampleY witnessSampleLaw →
      IndepFun (fun ω i ↦ witnessSampleX i ω) (fun ω j ↦ witnessSampleY j ω) witnessSampleLaw →
      P) : P :=
  h (by decide) ae_norm_witnessMu_le ae_norm_witnessNu_le measurable_witnessSampleX
    measurable_witnessSampleY map_witnessSampleX map_witnessSampleY iIndepFun_witnessSampleX
    iIndepFun_witnessSampleY indepFun_witnessSampleX_witnessSampleY

/-- **Theorem 2 Witness (`sampleComplexity_cost_*`)**: bias, MSE, and `t = 1` tail bounds hold
simultaneously on `(d = 2, n = 2, η = 1, witnessMu, witnessNu, witnessSampleLaw)`. -/
theorem witness_thm2_cost :
    (∃ C > 0,
      0 ≤ ∫ ω, empEntropicCost 1 (fun i ↦ witnessSampleX i ω)
        (fun j ↦ witnessSampleY j ω) ∂witnessSampleLaw - entropicCost 1 witnessMu witnessNu ∧
      |∫ ω, empEntropicCost 1 (fun i ↦ witnessSampleX i ω)
        (fun j ↦ witnessSampleY j ω) ∂witnessSampleLaw -
        entropicCost 1 witnessMu witnessNu| ≤ C / 2) ∧
    (∃ C > 0,
      ∫ ω, (empEntropicCost 1 (fun i ↦ witnessSampleX i ω) (fun j ↦ witnessSampleY j ω) -
        entropicCost 1 witnessMu witnessNu) ^ 2 ∂witnessSampleLaw ≤ C / 2) ∧
    (∃ C > 0,
      1 - 6 * Real.exp (-1) ≤ witnessSampleLaw.real {ω |
        |empEntropicCost 1 (fun i ↦ witnessSampleX i ω) (fun j ↦ witnessSampleY j ω) -
          entropicCost 1 witnessMu witnessNu| ≤ C * (1 / 2 + Real.sqrt (1 / 2))}) := by
  obtain ⟨C₁, hC₁, hbias⟩ := sampleComplexity_cost_bias (η := 1) zero_lt_one
  obtain ⟨C₂, hC₂, hmse⟩ := sampleComplexity_cost_mse (η := 1) zero_lt_one
  obtain ⟨C₃, hC₃, htail⟩ := sampleComplexity_cost_tail (η := 1) zero_lt_one
  refine ⟨⟨C₁, hC₁, ?_⟩, ⟨C₂, hC₂, ?_⟩, ⟨C₃, hC₃, ?_⟩⟩
  · simpa using apply_witnessSample fun a b c d e f g h1 h2 h3 ↦ hbias a b c d e f g h1 h2 h3
  · simpa using apply_witnessSample fun a b c d e f g h1 h2 h3 ↦ hmse a b c d e f g h1 h2 h3
  · simpa using (apply_witnessSample fun a b c d e f g h1 h2 h3 ↦
      htail a b c d e f g h1 h2 h3 zero_lt_one).1

/-- **Theorem 3 Witness (`sampleComplexity_map_*`)**: barycentric map MSE and `t = 1` tail bounds
hold simultaneously on `(d = 2, n = 2, η = 1, witnessMu, witnessNu, witnessSampleLaw)`. -/
theorem witness_thm3_map :
    (∃ C > 0,
      ∫ ω, (∫ x, ‖empBarycentricMap 1 (fun i ↦ witnessSampleX i ω)
        (fun j ↦ witnessSampleY j ω) x - popBarycentricMap 1 witnessMu witnessNu x‖ ^ 2
        ∂witnessMu) ∂witnessSampleLaw ≤ C / 2) ∧
    (∃ C > 0,
      1 - 8 * Real.exp (-1) ≤ witnessSampleLaw.real {ω |
        ∫ x, ‖empBarycentricMap 1 (fun i ↦ witnessSampleX i ω) (fun j ↦ witnessSampleY j ω) x -
          popBarycentricMap 1 witnessMu witnessNu x‖ ^ 2 ∂witnessMu ≤ C * 1 / 2}) := by
  obtain ⟨C₁, hC₁, hmse⟩ := sampleComplexity_map_mse (η := 1) zero_lt_one
  obtain ⟨C₂, hC₂, htail⟩ := sampleComplexity_map_tail (η := 1) zero_lt_one
  refine ⟨⟨C₁, hC₁, ?_⟩, ⟨C₂, hC₂, ?_⟩⟩
  · simpa using apply_witnessSample fun a b c d e f g h1 h2 h3 ↦ hmse a b c d e f g h1 h2 h3
  · simpa using (apply_witnessSample fun a b c d e f g h1 h2 h3 ↦
      htail a b c d e f g h1 h2 h3 zero_lt_one).1

/-- **Theorem 4 Witness (`sampleComplexity_density_*`)**: density MSE and `t = 1` joint tail
bounds hold simultaneously on `(d = 2, n = 2, η = 1, witnessMu, witnessNu, witnessSampleLaw)`. -/
theorem witness_thm4_density :
    (∃ C > 0,
      ∫ ω, (∫ z, (empDensity 1 (fun i ↦ witnessSampleX i ω) (fun j ↦ witnessSampleY j ω)
        z.1 z.2 - popDensity 1 witnessMu witnessNu z.1 z.2) ^ 2 ∂(witnessMu.prod witnessNu))
        ∂witnessSampleLaw ≤ C / 2) ∧
    (∃ C > 0,
      1 - 16 * Real.exp (-1) ≤ witnessSampleLaw.real {ω |
        (2 : ℝ)⁻¹ ^ 2 * ∑ i : Fin 2, ∑ j : Fin 2,
          (empDensity 1 (fun k ↦ witnessSampleX k ω) (fun l ↦ witnessSampleY l ω)
            (witnessSampleX i ω) (witnessSampleY j ω) -
            popDensity 1 witnessMu witnessNu (witnessSampleX i ω) (witnessSampleY j ω)) ^ 2 ≤
          C * 1 / 2 ∧
        ∫ z, (empDensity 1 (fun k ↦ witnessSampleX k ω) (fun l ↦ witnessSampleY l ω) z.1 z.2 -
          popDensity 1 witnessMu witnessNu z.1 z.2) ^ 2 ∂(witnessMu.prod witnessNu) ≤
          C * 1 / 2}) := by
  obtain ⟨C₁, hC₁, hmse⟩ := sampleComplexity_density_mse (η := 1) zero_lt_one
  obtain ⟨C₂, hC₂, htail⟩ := sampleComplexity_density_tail (η := 1) zero_lt_one
  refine ⟨⟨C₁, hC₁, ?_⟩, ⟨C₂, hC₂, ?_⟩⟩
  · simpa using apply_witnessSample fun a b c d e f g h1 h2 h3 ↦ hmse a b c d e f g h1 h2 h3
  · simpa using (apply_witnessSample fun a b c d e f g h1 h2 h3 ↦
      htail a b c d e f g h1 h2 h3 zero_lt_one).1

/-- **Theorem 5 Witness (`sampleComplexity_coupling_tail`)**: sub-Gaussian coupling deviation holds
for `witnessTestFun` at `t = 1` on `(d = 2, n = 2, η = 1, witnessMu, witnessNu,
witnessSampleLaw)`. -/
theorem witness_thm5_coupling :
    ∃ C > 0,
      1 - 18 * Real.exp (-(1 : ℝ) ^ 2) ≤ witnessSampleLaw.real {ω |
        |∫ z, witnessTestFun z ∂popOptimalCoupling 1 witnessMu witnessNu -
          ∫ z, witnessTestFun z ∂empOptimalCoupling 1 (fun i ↦ witnessSampleX i ω)
            (fun j ↦ witnessSampleY j ω)| ≤
          C * (eLpNorm witnessTestFun ⊤ (witnessMu.prod witnessNu)).toReal * 1 /
            Real.sqrt 2} := by
  obtain ⟨C, hC, htail⟩ := sampleComplexity_coupling_tail (η := 1) zero_lt_one
  refine ⟨C, hC, ?_⟩
  simpa using (apply_witnessSample fun a b c d e f g h1 h2 h3 ↦
    htail a b c d e f g h1 h2 h3 measurable_witnessTestFun eLpNorm_witnessTestFun_ne_top
      zero_lt_one).1

/-- **Theorem 6 Witness (`transferRegression_L2_rate`)**: `O(1 / n)` expected squared `L²(μ)`
error bound holds on `(d = 2, n = 2, η = 1, witnessMu, witnessNu, witnessTransferLaw,
witnessTransferSampleLaw)`. -/
theorem witness_thm6_transfer_regression :
    ∃ C > 0,
      ∫ ω₀, (∫ x, (empTransferReg 1 (fun i ↦ witnessTrX i ω₀)
        (fun j ↦ (witnessTrYA j ω₀).1) (fun j ↦ (witnessTrYA j ω₀).2) x -
        popTransferReg 1 witnessMu witnessNu witnessTransferLaw x) ^ 2 ∂witnessMu)
        ∂witnessTransferSampleLaw ≤ C / 2 := by
  obtain ⟨C, hC, hrate⟩ := transferRegression_L2_rate (η := 1) zero_lt_one
  have hxy : witnessTransferLaw.map (fun z ↦ (z.1, z.2.1)) =
      popOptimalCoupling 1 witnessMu witnessNu :=
    transferJointLaw_map_xy zero_lt_one ae_norm_witnessMu_le ae_norm_witnessNu_le witnessKernel
  have hA : ∀ᵐ z ∂witnessTransferLaw, |z.2.2| ≤ 1 :=
    ae_binary_witnessTransferLaw.mono fun _ hz ↦ by rcases hz with h | h <;> simp [h]
  refine ⟨C, hC, ?_⟩
  simpa using hrate (by decide : 0 < 2) ae_norm_witnessMu_le ae_norm_witnessNu_le hxy hA
    measurable_witnessTrX measurable_witnessTrYA map_witnessTrX map_witnessTrYA
    iIndepFun_witnessTrX iIndepFun_witnessTrYA indepFun_witnessTrX_witnessTrYA

/-- **Theorem 7 Witness (`measureReal_abs_empTransferReg_sub_popTransferReg_gt_le` and
`transferClassification_excessRisk_le`)**: pointwise `t = 1` tail bound at `witnessX0` and plug-in
classification excess risk bound with `α = 1`, `C₀ = 8 * Real.exp 5` hold simultaneously on the
same 2D witness setup. -/
theorem witness_thm7_transfer_classification :
    (witnessTransferSampleLaw.real {ω₀ |
      transferPointwiseConst 1 * Real.sqrt (1 / 2) <
        |empTransferReg 1 (fun i ↦ witnessTrX i ω₀) (fun j ↦ (witnessTrYA j ω₀).1)
          (fun j ↦ (witnessTrYA j ω₀).2) witnessX0 -
          popTransferReg 1 witnessMu witnessNu witnessTransferLaw witnessX0|} ≤
      8 * Real.exp (-1)) ∧
    (∃ C > 0,
      let ωXA := witnessTransferLaw.map (fun z ↦ (z.1, z.2.2))
      let ℓStar := bayesPlugIn (popTransferReg 1 witnessMu witnessNu witnessTransferLaw)
      let ℓn : WitnessTransferOmega → EuclideanSpace ℝ (Fin 2) → ℝ := fun ω₀ ↦
        bayesPlugIn (empTransferReg 1 (fun i ↦ witnessTrX i ω₀)
          (fun j ↦ (witnessTrYA j ω₀).1) (fun j ↦ (witnessTrYA j ω₀).2))
      ∫ ω₀, (ωXA.real {p | ℓn ω₀ p.1 ≠ p.2} - ωXA.real {p | ℓStar p.1 ≠ p.2})
        ∂witnessTransferSampleLaw ≤ C * (2 : ℝ) ^ (-(1 + (1 : ℝ)) / 2)) := by
  have hxy : witnessTransferLaw.map (fun z ↦ (z.1, z.2.1)) =
      popOptimalCoupling 1 witnessMu witnessNu :=
    transferJointLaw_map_xy zero_lt_one ae_norm_witnessMu_le ae_norm_witnessNu_le witnessKernel
  have hA : ∀ᵐ z ∂witnessTransferLaw, |z.2.2| ≤ 1 :=
    ae_binary_witnessTransferLaw.mono fun _ hz ↦ by rcases hz with h | h <;> simp [h]
  have hpt : witnessTransferSampleLaw.real {ω₀ |
      transferPointwiseConst 1 * Real.sqrt (1 / 2) <
        |empTransferReg 1 (fun i ↦ witnessTrX i ω₀) (fun j ↦ (witnessTrYA j ω₀).1)
          (fun j ↦ (witnessTrYA j ω₀).2) witnessX0 -
          popTransferReg 1 witnessMu witnessNu witnessTransferLaw witnessX0|} ≤
      8 * Real.exp (-1) := by
    simpa using measureReal_abs_empTransferReg_sub_popTransferReg_gt_le (n := 2) (η := 1)
      (by decide : 0 < 2) zero_lt_one ae_norm_witnessMu_le ae_norm_witnessNu_le hxy hA
      measurable_witnessTrX measurable_witnessTrYA map_witnessTrX map_witnessTrYA
      iIndepFun_witnessTrX iIndepFun_witnessTrYA indepFun_witnessTrX_witnessTrYA
      norm_witnessX0_le zero_lt_one
  obtain ⟨C, hC, hclass⟩ := transferClassification_excessRisk_le (η := 1) (α := 1)
    (C₀ := 8 * Real.exp 5) zero_lt_one zero_lt_one (by positivity)
  refine ⟨hpt, C, hC, ?_⟩
  have hcl := hclass (by decide : 0 < 2) ae_norm_witnessMu_le ae_norm_witnessNu_le
    ae_binary_witnessTransferLaw isMammenTsybakov_witness
    measurable_witnessTrX measurable_witnessTrYA map_witnessTrX map_witnessTrYA
    iIndepFun_witnessTrX iIndepFun_witnessTrYA indepFun_witnessTrX_witnessTrYA
  dsimp only at hcl ⊢
  dsimp only [witnessTransferLaw]
  simpa using hcl

end Papers.arxiv_2206_13472
