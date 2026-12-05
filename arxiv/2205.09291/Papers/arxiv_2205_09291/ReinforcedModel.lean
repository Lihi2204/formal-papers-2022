module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amarjit Budhiraja, Adam Waterbury, "Empirical Measure Large Deviations for Reinforced Chains on
Finite Spaces", arXiv:2205.09291 (v1), https://arxiv.org/abs/2205.09291. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2205_09291.Defs
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Reinforced Chain Model, Canonical Law, Examples, and Sanov Specialization

This module formalizes the finite-state linearly reinforced chain model from Budhiraja and Waterbury
(`arXiv:2205.09291v1`), constructs its canonical path law via the Ionescu–Tulcea theorem, proves
uniqueness of finite-dimensional prefix distributions and empirical-measure marginals, and
verifies the examples and Sanov specialization from Section 1.4.

## Main declarations

- `Papers.arxiv_2205_09291.IsReinforcedChain`: predicate characterizing a finite-state
  reinforced chain `(P, X)` started at `x₀` with transition matrix `A`.
- `Papers.arxiv_2205_09291.empiricalSeq`: empirical probability measure sequence
  `n ↦ L^{n+1}` of a stochastic sequence `X : ℕ → Ω → Fin d`.
- `Papers.arxiv_2205_09291.reinforcedStepKernel`,
  `Papers.arxiv_2205_09291.canonicalReinforcedLaw`,
  `Papers.arxiv_2205_09291.isReinforcedChain_canonical`: Ionescu–Tulcea construction of
  the canonical reinforced chain on `ℕ → Fin d`.
- `Papers.arxiv_2205_09291.prefixWeight`,
  `Papers.arxiv_2205_09291.IsReinforcedChain.measure_prefix_eq`,
  `Papers.arxiv_2205_09291.IsReinforcedChain.map_prefix_eq`,
  `Papers.arxiv_2205_09291.IsReinforcedChain.map_empiricalSeq_eq_canonical`:
  exact prefix weights and equality of finite-prefix and empirical-measure laws.
- `Papers.arxiv_2205_09291.exampleQsdMatrix`,
  `Papers.arxiv_2205_09291.isPosStochasticMatrix_exampleQsdMatrix`,
  `Papers.arxiv_2205_09291.exampleInterpMatrix`,
  `Papers.arxiv_2205_09291.isPosStochasticMatrix_exampleInterpMatrix`,
  `Papers.arxiv_2205_09291.rateFun_eq_relEnt_of_const_rows`:
  the quasi-stationary, interpolated, and Sanov special cases.

## Source correspondence

- Model definition: `IsReinforcedChain`, `empiricalSeq`,
  `reinforcedStepKernel`, `canonicalReinforcedLaw`, `isReinforcedChain_canonical`.
- Example 3 (a)–(c): `exampleQsdMatrix`, `isPosStochasticMatrix_exampleQsdMatrix`,
  `exampleInterpMatrix`, `isPosStochasticMatrix_exampleInterpMatrix`.
- Remark 4: `rateFun_eq_relEnt_of_const_rows`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_09291

/-! ### 1. Reinforced Chain Predicate and Empirical Sequence -/

section ReinforcedModelDef

variable {d : ℕ}

/-- A `Fin d`-valued process `X` under `P` is a linearly reinforced chain started at `x₀` with
strictly positive stochastic matrix `A` if `P` is a probability measure, each `X n` is measurable,
`X 0 = x₀` `P`-a.s., and `P(X_{n+1} = y ∣ X_0, ..., X_n) = K(L^{n+1})(y)`. -/
def IsReinforcedChain (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (x₀ : Fin d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → Fin d) : Prop :=
  IsProbabilityMeasure P ∧ (∀ n : ℕ, Measurable (X n)) ∧ (∀ᵐ ω ∂P, X 0 ω = x₀) ∧
    ∀ (n : ℕ) (w : Fin (n + 1) → Fin d) (y : Fin d),
      P ({ω | (∀ i : Fin (n + 1), X i ω = w i) ∧ X (n + 1) ω = y}) =
        ENNReal.ofReal
          (probVec (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype w)) y) *
          P ({ω | ∀ i : Fin (n + 1), X i ω = w i})

/-- Unfolding formula for `IsReinforcedChain`. -/
lemma isReinforcedChain_def (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (x₀ : Fin d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → Fin d) :
    IsReinforcedChain A hA x₀ P X =
      (IsProbabilityMeasure P ∧ (∀ n : ℕ, Measurable (X n)) ∧ (∀ᵐ ω ∂P, X 0 ω = x₀) ∧
        ∀ (n : ℕ) (w : Fin (n + 1) → Fin d) (y : Fin d),
          P ({ω | (∀ i : Fin (n + 1), X i ω = w i) ∧ X (n + 1) ω = y}) =
            ENNReal.ofReal
              (probVec (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype w)) y) *
              P ({ω | ∀ i : Fin (n + 1), X i ω = w i})) := rfl

/-- The empirical measure sequence `empiricalSeq X n ω = (n + 1)⁻¹ ∑_{i=0}^n δ_{X_i(ω)}`
corresponding to `L^{n+1}` in the model. -/
noncomputable def empiricalSeq {Ω : Type*} (X : ℕ → Ω → Fin d) (n : ℕ) (ω : Ω) :
    ProbabilityMeasure (Fin d) :=
  TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n

/-- Unfolding formula for `empiricalSeq`. -/
lemma empiricalSeq_def {Ω : Type*} (X : ℕ → Ω → Fin d) (n : ℕ) (ω : Ω) :
    empiricalSeq X n ω = TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n := rfl

/-- Each empirical measure `empiricalSeq X n` is measurable when all coordinates `X i` are
measurable. -/
@[fun_prop]
lemma measurable_empiricalSeq {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → Fin d}
    (hX : ∀ i : ℕ, Measurable (X i)) (n : ℕ) :
    Measurable (empiricalSeq X n) :=
  TauCeti.Probability.measurable_empiricalMeasure n fun i _ ↦ hX i

/-- Explicit coordinate average `(K(L^{n+1}))(y) = (n + 1)⁻¹ ∑_{i=0}^n A(w_i, y)`. -/
lemma probVec_kernelMap_empiricalMeasureOfFintype (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {n : ℕ} (w : Fin (n + 1) → Fin d) (y : Fin d) :
    probVec (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype w)) y =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), A (w i) y := by
  rw [probVec_kernelMap]
  simp_rw [probVec_empiricalMeasureOfFintype, Fintype.card_fin, mul_assoc, Finset.sum_mul,
    ite_mul, one_mul, zero_mul, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_ite_eq Finset.univ (w i)]
  simp

end ReinforcedModelDef

/-! ### 2. Canonical Construction via Ionescu–Tulcea and Uniqueness of Laws -/

section CanonicalModel

variable {d : ℕ}

/-- `kernelMap A hA` is measurable for the Giry σ-algebra on `ProbabilityMeasure (Fin d)`. -/
@[fun_prop]
lemma measurable_kernelMap (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A) :
    Measurable (kernelMap A hA) := by
  rw [measurable_iff_forall_probVec]
  intro y
  simp_rw [probVec_kernelMap]
  exact Finset.measurable_sum Finset.univ fun x _ ↦ (measurable_probVec x).mul_const (A x y)

private lemma empiricalMeasure_eq_empiricalMeasureOfFintype (x : ℕ → Fin d) (n : ℕ) :
    TauCeti.Probability.empiricalMeasure x n =
      TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ x i) := by
  refine ext_probVec fun y ↦ ?_
  rw [probVec_empiricalMeasure, probVec_empiricalMeasureOfFintype, Fintype.card_fin,
    ← Fin.sum_univ_eq_sum_range]

private def finToIicPrefix (n : ℕ) (w : Fin (n + 1) → Fin d) : Π _ : Finset.Iic n, Fin d :=
  fun i ↦ w ⟨i.1, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp i.2)⟩

/-- One-step transition kernel `κ n` taking a path prefix on `Finset.Iic n` to the reinforced
next-step distribution `K(L^{n+1})` on `Fin d`. -/
noncomputable def reinforcedStepKernel (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, Fin d) (Fin d) where
  toFun w :=
    (kernelMap A hA
      (TauCeti.Probability.empiricalMeasureOfFintype
        (fun i : Fin (n + 1) ↦ w ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩)) :
      Measure (Fin d))
  measurable' :=
    measurable_subtype_coe.comp
      ((measurable_kernelMap A hA).comp
        (TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
          (Measurable.of_eval fun _ : Fin (n + 1) ↦ measurable_pi_apply _)))

/-- Evaluation of `reinforcedStepKernel A hA n` at a prefix `w`. -/
lemma reinforcedStepKernel_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (n : ℕ) (w : Π _ : Finset.Iic n, Fin d) :
    reinforcedStepKernel A hA n w =
      (kernelMap A hA
        (TauCeti.Probability.empiricalMeasureOfFintype
          (fun i : Fin (n + 1) ↦ w ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩)) :
        Measure (Fin d)) := rfl

/-- Singleton probability under `reinforcedStepKernel A hA n`. -/
@[simp]
lemma reinforcedStepKernel_apply_singleton (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (n : ℕ) (w : Π _ : Finset.Iic n, Fin d) (y : Fin d) :
    reinforcedStepKernel A hA n w {y} =
      ENNReal.ofReal
        (probVec (kernelMap A hA
          (TauCeti.Probability.empiricalMeasureOfFintype
            (fun i : Fin (n + 1) ↦ w ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩))) y) := by
  rw [reinforcedStepKernel_apply, probVec_def, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Each transition kernel `reinforcedStepKernel A hA n` is a Markov kernel. -/
instance isMarkovKernel_reinforcedStepKernel (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (n : ℕ) :
    IsMarkovKernel (reinforcedStepKernel A hA n) :=
  ⟨fun w ↦ by rw [reinforcedStepKernel_apply]; infer_instance⟩

/-- Canonical path-space probability measure of the reinforced chain with transition matrix `A`
and initial state `x₀`, constructed via `ProbabilityTheory.Kernel.trajMeasure`. -/
noncomputable def canonicalReinforcedLaw (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) : Measure (ℕ → Fin d) :=
  ProbabilityTheory.Kernel.trajMeasure (Measure.dirac x₀) (reinforcedStepKernel A hA)

/-- Unfolding formula for `canonicalReinforcedLaw`. -/
lemma canonicalReinforcedLaw_def (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) :
    canonicalReinforcedLaw A hA x₀ =
      ProbabilityTheory.Kernel.trajMeasure (Measure.dirac x₀)
        (reinforcedStepKernel A hA) := rfl

/-- `canonicalReinforcedLaw A hA x₀` is a probability measure. -/
instance isProbabilityMeasure_canonicalReinforcedLaw (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) :
    IsProbabilityMeasure (canonicalReinforcedLaw A hA x₀) := by
  rw [canonicalReinforcedLaw_def]
  infer_instance

private lemma map_eval_zero_canonicalReinforcedLaw (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) :
    (canonicalReinforcedLaw A hA x₀).map (fun x : ℕ → Fin d ↦ x 0) = Measure.dirac x₀ := by
  let e : (Π _ : Finset.Iic 0, Fin d) ≃ᵐ Fin d :=
    MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Fin d)
  have hcomp : (fun x : ℕ → Fin d ↦ x 0) =
      e ∘ Preorder.frestrictLe (π := fun _ ↦ Fin d) 0 := by
    ext x
    rfl
  rw [hcomp, ← Measure.map_map e.measurable (Preorder.measurable_frestrictLe 0)]
  rw [canonicalReinforcedLaw_def, ProbabilityTheory.Kernel.trajMeasure,
    Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
    ProbabilityTheory.Kernel.traj_map_frestrictLe, ProbabilityTheory.Kernel.partialTraj_self,
    Measure.id_comp, Measure.map_map e.measurable e.symm.measurable]
  simp [e]

/-- The canonical coordinate process `fun n x ↦ x n` under `canonicalReinforcedLaw A hA x₀`
is a reinforced chain with transition matrix `A` and initial state `x₀`. -/
theorem isReinforcedChain_canonical (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) :
    IsReinforcedChain A hA x₀ (canonicalReinforcedLaw A hA x₀) (fun n x ↦ x n) := by
  refine ⟨inferInstance, fun n ↦ measurable_pi_apply n, ?_, fun n w y ↦ ?_⟩
  · rw [ae_iff]
    have hmap := map_eval_zero_canonicalReinforcedLaw A hA x₀
    have hnull : (canonicalReinforcedLaw A hA x₀) ({x : ℕ → Fin d | x 0 ≠ x₀}) =
        ((canonicalReinforcedLaw A hA x₀).map (fun x : ℕ → Fin d ↦ x 0)) {x₀}ᶜ := by
      rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x₀).compl]
      rfl
    rw [hnull, hmap, Measure.dirac_apply' x₀ (measurableSet_singleton x₀).compl]
    simp
  · let w' : Π _ : Finset.Iic n, Fin d := finToIicPrefix n w
    have hpre_pair :
        {x : ℕ → Fin d | (∀ i : Fin (n + 1), x i = w i) ∧ x (n + 1) = y} =
          (fun x : ℕ → Fin d ↦
            (Preorder.frestrictLe (π := fun _ ↦ Fin d) n x, x (n + 1))) ⁻¹' ({w'} ×ˢ {y}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
        funext_iff]
      constructor
      · rintro ⟨hw, hy⟩
        refine ⟨fun i ↦ ?_, hy⟩
        exact hw ⟨i.1, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp i.2)⟩
      · rintro ⟨hw', hy⟩
        refine ⟨fun i ↦ ?_, hy⟩
        exact hw' ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩
    have hpre_fst :
        {x : ℕ → Fin d | ∀ i : Fin (n + 1), x i = w i} =
          Preorder.frestrictLe (π := fun _ ↦ Fin d) n ⁻¹' {w'} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
      constructor
      · intro hw i
        exact hw ⟨i.1, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp i.2)⟩
      · intro hw' i
        exact hw' ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩
    have hcompProd :=
      (ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ ↦ Fin d)
        (μ₀ := Measure.dirac x₀) (κ := reinforcedStepKernel A hA) (a := n)).symm
    have hmeas_pair :
        Measurable (fun x : ℕ → Fin d ↦
          (Preorder.frestrictLe (π := fun _ ↦ Fin d) n x, x (n + 1))) :=
      (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
    rw [hpre_pair, ← Measure.map_apply hmeas_pair
        ((measurableSet_singleton w').prod (measurableSet_singleton y)),
      canonicalReinforcedLaw_def, hcompProd,
      Measure.compProd_apply_prod (measurableSet_singleton w') (measurableSet_singleton y),
      lintegral_singleton, reinforcedStepKernel_apply_singleton]
    have heq_w :
        (fun i : Fin (n + 1) ↦ w' ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩) = w := rfl
    rw [heq_w, ← canonicalReinforcedLaw_def,
      Measure.map_apply (Preorder.measurable_frestrictLe n) (measurableSet_singleton w'),
      hpre_fst]

/-- Recursive cylinder-prefix probability weight of `w : Fin (n + 1) → Fin d` for a reinforced
chain with transition matrix `A` and initial state `x₀`. -/
noncomputable def prefixWeight (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (x₀ : Fin d) : {n : ℕ} → (Fin (n + 1) → Fin d) → ℝ≥0∞
  | 0, w => if w 0 = x₀ then 1 else 0
  | n + 1, w =>
    let w' : Fin (n + 1) → Fin d := fun i ↦ w i.castSucc
    ENNReal.ofReal
      (probVec (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype w'))
        (w (Fin.last (n + 1)))) *
      prefixWeight A hA x₀ w'

/-- Base case of `prefixWeight` on length-1 prefixes. -/
@[simp]
lemma prefixWeight_zero (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (x₀ : Fin d) (w : Fin 1 → Fin d) :
    prefixWeight A hA x₀ w = if w 0 = x₀ then 1 else 0 := rfl

/-- Recursive step of `prefixWeight` on prefixes of length `n + 2`. -/
lemma prefixWeight_succ (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (x₀ : Fin d) {n : ℕ} (w : Fin (n + 2) → Fin d) :
    prefixWeight A hA x₀ w =
      ENNReal.ofReal
        (probVec (kernelMap A hA
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ w i.castSucc)))
          (w (Fin.last (n + 1)))) *
        prefixWeight A hA x₀ (fun i : Fin (n + 1) ↦ w i.castSucc) := rfl

/-- Any reinforced chain `(P, X)` assigns probability `prefixWeight A hA x₀ w` to the prefix
cylinder `{ω | ∀ i, X i ω = w i}`. -/
theorem IsReinforcedChain.measure_prefix_eq {A : Matrix (Fin d) (Fin d) ℝ}
    {hA : IsPosStochasticMatrix A} {x₀ : Fin d} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Fin d} (hX : IsReinforcedChain A hA x₀ P X)
    {n : ℕ} (w : Fin (n + 1) → Fin d) :
    P {ω | ∀ i : Fin (n + 1), X i ω = w i} = prefixWeight A hA x₀ w := by
  have : IsProbabilityMeasure P := hX.1
  induction n with
  | zero =>
    have hset : {ω | ∀ i : Fin 1, X i ω = w i} = {ω | X 0 ω = w 0} := by
      ext ω
      exact Fin.forall_fin_one
    rw [hset, prefixWeight_zero]
    by_cases hw : w 0 = x₀
    · simp only [hw, ↓reduceIte]
      have hcompl : P {ω | X 0 ω = x₀}ᶜ = 0 := by
        rw [Set.compl_ofPred]
        exact ae_iff.mp hX.2.2.1
      have hm : MeasurableSet {ω | X 0 ω = x₀} := (hX.2.1 0) (measurableSet_singleton x₀)
      have hsum := measure_add_measure_compl hm (μ := P)
      rw [hcompl, add_zero, measure_univ] at hsum
      exact hsum
    · simp only [hw, ↓reduceIte]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hX.2.2.1)
      intro h0
      exact hw (h0 ▸ hω.symm)
  | succ n ih =>
    let w' : Fin (n + 1) → Fin d := fun i ↦ w i.castSucc
    have hset :
        {ω | ∀ i : Fin (n + 2), X i ω = w i} =
          {ω | (∀ i : Fin (n + 1), X i ω = w' i) ∧ X (n + 1) ω = w (Fin.last (n + 1))} := by
      ext ω
      simpa [w', Fin.last] using Fin.forall_fin_succ' (P := fun i ↦ X i ω = w i)
    rw [hset, hX.2.2.2 n w' (w (Fin.last (n + 1))), ih w', prefixWeight_succ]

/-- Every reinforced chain has the same finite-prefix pushforward laws as
`canonicalReinforcedLaw`. -/
theorem IsReinforcedChain.map_prefix_eq {A : Matrix (Fin d) (Fin d) ℝ}
    {hA : IsPosStochasticMatrix A} {x₀ : Fin d} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Fin d} (hX : IsReinforcedChain A hA x₀ P X) (n : ℕ) :
    P.map (fun ω (i : Fin (n + 1)) ↦ X i ω) =
      (canonicalReinforcedLaw A hA x₀).map (fun x (i : Fin (n + 1)) ↦ x i) := by
  refine Measure.ext_of_singleton fun w ↦ ?_
  have hmX : Measurable (fun ω (i : Fin (n + 1)) ↦ X i ω) :=
    Measurable.of_eval fun i ↦ hX.2.1 i.1
  have hmC : Measurable (fun x : ℕ → Fin d ↦ fun (i : Fin (n + 1)) ↦ x i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  rw [Measure.map_apply hmX (measurableSet_singleton w),
    Measure.map_apply hmC (measurableSet_singleton w)]
  have hL : (fun ω (i : Fin (n + 1)) ↦ X i ω) ⁻¹' {w} =
      {ω | ∀ i : Fin (n + 1), X i ω = w i} := by
    ext ω; simp [funext_iff]
  have hR : (fun x : ℕ → Fin d ↦ fun (i : Fin (n + 1)) ↦ x i) ⁻¹' {w} =
      {x : ℕ → Fin d | ∀ i : Fin (n + 1), x i = w i} := by
    ext x; simp [funext_iff]
  rw [hL, hR, hX.measure_prefix_eq w, (isReinforcedChain_canonical A hA x₀).measure_prefix_eq w]

/-- Every reinforced chain has the same `n`-th empirical-measure law `P.map (empiricalSeq X n)`
as the canonical reinforced chain. -/
theorem IsReinforcedChain.map_empiricalSeq_eq_canonical {A : Matrix (Fin d) (Fin d) ℝ}
    {hA : IsPosStochasticMatrix A} {x₀ : Fin d} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Fin d} (hX : IsReinforcedChain A hA x₀ P X) (n : ℕ) :
    P.map (empiricalSeq X n) =
      (canonicalReinforcedLaw A hA x₀).map (empiricalSeq (fun i (x : ℕ → Fin d) ↦ x i) n) := by
  have hmX : Measurable (fun ω (i : Fin (n + 1)) ↦ X i ω) :=
    Measurable.of_eval fun i ↦ hX.2.1 i.1
  have hmC : Measurable (fun x : ℕ → Fin d ↦ fun (i : Fin (n + 1)) ↦ x i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hmE : Measurable (TauCeti.Probability.empiricalMeasureOfFintype :
      (Fin (n + 1) → Fin d) → ProbabilityMeasure (Fin d)) :=
    TauCeti.Probability.measurable_empiricalMeasureOfFintype
  have heqX : empiricalSeq X n =
      TauCeti.Probability.empiricalMeasureOfFintype ∘ (fun ω (i : Fin (n + 1)) ↦ X i ω) :=
    funext fun ω ↦ empiricalMeasure_eq_empiricalMeasureOfFintype (fun i ↦ X i ω) n
  have heqC : empiricalSeq (fun i (x : ℕ → Fin d) ↦ x i) n =
      TauCeti.Probability.empiricalMeasureOfFintype ∘
        (fun x : ℕ → Fin d ↦ fun (i : Fin (n + 1)) ↦ x i) :=
    funext fun x ↦ empiricalMeasure_eq_empiricalMeasureOfFintype x n
  rw [heqX, heqC, ← Measure.map_map hmE hmX, ← Measure.map_map hmE hmC, hX.map_prefix_eq n]

end CanonicalModel

/-! ### 3. Example 3 (a)–(c) and Remark 4 -/

section ExamplesAndSanov

variable {d : ℕ}

/-- Quasi-stationary approximation transition matrix `P^o + p₀ I`, where `p` is a probability
measure on `Fin (d + 1)` and `p^o` is its restriction to `Fin d` (`i ↦ i.succ`). -/
noncomputable def exampleQsdMatrix (p : ProbabilityMeasure (Fin (d + 1))) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun x y ↦ probVec p y.succ + if x = y then probVec p 0 else 0

/-- Entrywise evaluation of `exampleQsdMatrix`. -/
@[simp]
lemma exampleQsdMatrix_apply (p : ProbabilityMeasure (Fin (d + 1))) (x y : Fin d) :
    exampleQsdMatrix p x y = probVec p y.succ + if x = y then probVec p 0 else 0 := rfl

/-- `exampleQsdMatrix p` is a strictly positive stochastic matrix whenever `p` assigns strictly
positive mass to every element of `Fin (d + 1)`. -/
theorem isPosStochasticMatrix_exampleQsdMatrix {p : ProbabilityMeasure (Fin (d + 1))}
    (hp : ∀ z : Fin (d + 1), 0 < probVec p z) :
    IsPosStochasticMatrix (exampleQsdMatrix p) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [exampleQsdMatrix_apply]
    have hy : 0 < probVec p y.succ := hp y.succ
    have hdiag : 0 ≤ if x = y then probVec p 0 else 0 := by
      split_ifs
      · exact (hp 0).le
      · exact le_rfl
    linarith
  · simp only [exampleQsdMatrix_apply, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    have hsum := sum_probVec_eq_one p
    rw [Fin.sum_univ_succ] at hsum
    linarith

/-- Convex combination transition matrix `α P^o + (1 - α) B` interpolating between an i.i.d.
distribution `p` and a row-stochastic matrix `B`. -/
noncomputable def exampleInterpMatrix (α : ℝ) (p : ProbabilityMeasure (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun x y ↦ α * probVec p y + (1 - α) * B x y

/-- Entrywise evaluation of `exampleInterpMatrix`. -/
@[simp]
lemma exampleInterpMatrix_apply (α : ℝ) (p : ProbabilityMeasure (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d) :
    exampleInterpMatrix α p B x y = α * probVec p y + (1 - α) * B x y := rfl

/-- `exampleInterpMatrix α p B` is a strictly positive stochastic matrix whenever `α ∈ (0, 1)`,
`p` has full support on `Fin d`, and `B` is row-stochastic. -/
theorem isPosStochasticMatrix_exampleInterpMatrix {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {p : ProbabilityMeasure (Fin d)} (hp : ∀ y : Fin d, 0 < probVec p y)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsStochasticMatrix B) :
    IsPosStochasticMatrix (exampleInterpMatrix α p B) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [exampleInterpMatrix_apply]
    have h1 : 0 < α * probVec p y := mul_pos hα.1 (hp y)
    have h2 : 0 ≤ (1 - α) * B x y :=
      mul_nonneg (sub_nonneg.mpr hα.2.le) (hB.1 x y)
    linarith
  · simp only [exampleInterpMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_probVec_eq_one, hB.2 x]
    ring

private lemma mul_log_div_ge_tangent {u m p : ℝ} (hu : 0 ≤ u) (hm : 0 < m) (hp : 0 < p) :
    m * Real.log (m / p) + (Real.log (m / p) + 1) * (u - m) ≤ u * Real.log (u / p) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp only [zero_div, Real.log_zero, mul_zero, zero_sub]
    linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hm hu_pos)
    have hmul : 0 ≤ u * (m / u - 1 - Real.log (m / u)) :=
      mul_nonneg hu_pos.le (sub_nonneg.mpr hlog)
    rw [Real.log_div hm.ne' hp.ne', Real.log_div hu_pos.ne' hp.ne',
      Real.log_div hm.ne' hu_pos.ne'] at *
    have hid : u * (m / u - 1 - (Real.log m - Real.log u)) =
        u * (Real.log u - Real.log p) -
          (m * (Real.log m - Real.log p) + (Real.log m - Real.log p + 1) * (u - m)) := by
      field_simp [hu_pos.ne']
      ring
    linarith

private lemma abs_mul_log_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |u * Real.log u| ≤ 1 := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp
  · have hnonpos : u * Real.log u ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hu_pos.le (Real.log_nonpos hu_pos.le hu1)
    rw [abs_of_nonpos hnonpos]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    rw [Real.log_inv] at hlog
    have hmul : u * (-Real.log u) ≤ u * (u⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hlog hu_pos.le
    have hcancel : u * (u⁻¹ - 1) = 1 - u := by
      rw [mul_sub, mul_inv_cancel₀ hu_pos.ne', mul_one]
    linarith

/-- When every row of `A` equals `probVec p`, the infinite-horizon discounted rate function
`rateFun A hA m` reduces to the Sanov relative entropy `relEnt m p`. -/
theorem rateFun_eq_relEnt_of_const_rows {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) {p : ProbabilityMeasure (Fin d)}
    (hrows : ∀ x y : Fin d, A x y = probVec p y) (m : ProbabilityMeasure (Fin d)) :
    rateFun A hA m = relEnt m p := by
  have hp_pos : ∀ y : Fin d, 0 < probVec p y := by
    intro y
    rw [← hrows y y]
    exact hA.pos y y
  have hK : ∀ q : ProbabilityMeasure (Fin d), kernelMap A hA q = p := by
    intro q
    refine ext_probVec fun y ↦ ?_
    simp only [probVec_kernelMap, hrows _ y, ← Finset.sum_mul, sum_probVec_eq_one, one_mul]
  have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ioi (0 : ℝ)) volume := by
    simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  refine le_antisymm ?_ ?_
  · have hle := rateFun_le_controlCost A hA (solvesControlEq_const m)
    refine hle.trans_eq ?_
    simp only [controlCost_def, ContinuousMap.const_apply, hK m]
    rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  · refine le_csInf ?_ ?_
    · exact ⟨controlCost A hA (fun _ ↦ m) (ContinuousMap.const ℝ≥0 m),
        fun _ ↦ m, ContinuousMap.const ℝ≥0 m, solvesControlEq_const m, rfl⟩
    · rintro c ⟨η, M, hsol, rfl⟩
      simp only [controlCost_def, hK]
      have hcoord_int (y : Fin d) :
          IntegrableOn
            (fun s : ℝ ↦ Real.exp (-s) *
              (probVec (η s) y * Real.log (probVec (η s) y / probVec p y)))
            (Set.Ioi (0 : ℝ)) volume := by
        refine (hexp_int.mul_const (1 + |Real.log (probVec p y)|)).mono' ?_ ?_
        · have hm : Measurable fun s ↦ probVec (η s) y := (measurable_probVec y).comp hsol.1
          exact ((Real.continuous_exp.comp continuous_neg).measurable.mul
            (hm.mul (Real.measurable_log.comp (hm.div_const _)))).aestronglyMeasurable
        · refine Eventually.of_forall fun s ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hu0 := probVec_nonneg (η s) y
          have hu1 := probVec_le_one (η s) y
          rcases hu0.eq_or_lt with hu_zero | hu_pos
          · rw [← hu_zero]
            simpa only [zero_mul, abs_zero] using add_nonneg zero_le_one (abs_nonneg _)
          · rw [Real.log_div hu_pos.ne' (hp_pos y).ne', mul_sub]
            calc
              |probVec (η s) y * Real.log (probVec (η s) y) -
                  probVec (η s) y * Real.log (probVec p y)|
                  ≤ |probVec (η s) y * Real.log (probVec (η s) y)| +
                    |probVec (η s) y * Real.log (probVec p y)| := abs_sub _ _
              _ ≤ 1 + 1 * |Real.log (probVec p y)| := by
                  refine add_le_add (abs_mul_log_le_one hu_pos.le hu1) ?_
                  rw [abs_mul, abs_of_nonneg hu_pos.le]
                  exact mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
              _ = 1 + |Real.log (probVec p y)| := by rw [one_mul]
      have hterm_le (y : Fin d) :
          probVec m y * Real.log (probVec m y / probVec p y) ≤
            ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) *
              (probVec (η s) y * Real.log (probVec (η s) y / probVec p y)) := by
        have hint_u : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * probVec (η s) y)
            (Set.Ioi (0 : ℝ)) volume := by
          refine hexp_int.mono' ?_ (Eventually.of_forall fun s ↦ ?_)
          · exact ((Real.continuous_exp.comp continuous_neg).measurable.mul
              ((measurable_probVec y).comp hsol.1)).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
              abs_of_nonneg (probVec_nonneg _ _)]
            exact mul_le_of_le_one_right (Real.exp_pos _).le (probVec_le_one _ _)
        rcases (probVec_nonneg m y).eq_or_lt with hm_zero | hm_pos
        · have hint_eq0 : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * probVec (η s) y = 0 := by
            rw [hsol.integral_exp_neg_probVec y, ← hm_zero]
          have hae0 : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))),
              Real.exp (-s) * probVec (η s) y = 0 :=
            (integral_eq_zero_iff_of_nonneg_ae
              (Eventually.of_forall fun s ↦ mul_nonneg (Real.exp_pos _).le (probVec_nonneg _ _))
              hint_u).mp hint_eq0
          have hae_integrand : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))),
              Real.exp (-s) * (probVec (η s) y * Real.log (probVec (η s) y / probVec p y)) = 0 := by
            filter_upwards [hae0] with s hs
            have hη : probVec (η s) y = 0 :=
              (mul_eq_zero.mp hs).resolve_left (Real.exp_pos _).ne'
            simp [hη]
          rw [← hm_zero, zero_mul, integral_eq_zero_of_ae hae_integrand]
        · let a0 : ℝ := probVec m y * Real.log (probVec m y / probVec p y)
          let b0 : ℝ := Real.log (probVec m y / probVec p y) + 1
          let lhsFn : ℝ → ℝ := fun s ↦
            Real.exp (-s) * (a0 + b0 * (probVec (η s) y - probVec m y))
          have hlhs_eq : lhsFn = fun s ↦
              (a0 - b0 * probVec m y) * Real.exp (-s) +
                b0 * (Real.exp (-s) * probVec (η s) y) := by
            ext s
            dsimp [lhsFn]
            ring
          have hlhs_int : IntegrableOn lhsFn (Set.Ioi (0 : ℝ)) volume := by
            rw [hlhs_eq]
            exact (hexp_int.const_mul _).add (hint_u.const_mul _)
          have hcalc : ∫ s in Set.Ioi (0 : ℝ), lhsFn s = a0 := by
            rw [hlhs_eq, integral_add (hexp_int.const_mul _) (hint_u.const_mul _),
              integral_const_mul, integral_const_mul, integral_exp_neg_Ioi_zero,
              hsol.integral_exp_neg_probVec y]
            ring
          change a0 ≤ _
          rw [← hcalc]
          refine setIntegral_mono_on hlhs_int (hcoord_int y) measurableSet_Ioi fun s _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (mul_log_div_ge_tangent (probVec_nonneg (η s) y) hm_pos (hp_pos y))
            (Real.exp_pos _).le
      calc
        relEnt m p = ∑ y : Fin d, probVec m y * Real.log (probVec m y / probVec p y) :=
            relEnt_eq_sum hp_pos
        _ ≤ ∑ y : Fin d, ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) *
              (probVec (η s) y * Real.log (probVec (η s) y / probVec p y)) :=
            Finset.sum_le_sum fun y _ ↦ hterm_le y
        _ = ∫ s in Set.Ioi (0 : ℝ), ∑ y : Fin d, Real.exp (-s) *
              (probVec (η s) y * Real.log (probVec (η s) y / probVec p y)) :=
            (integral_finsetSum Finset.univ fun y _ ↦ hcoord_int y).symm
        _ = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * relEnt (η s) p := by
            refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
            rw [← Finset.mul_sum, relEnt_eq_sum hp_pos]

end ExamplesAndSanov

end Papers.arxiv_2205_09291
