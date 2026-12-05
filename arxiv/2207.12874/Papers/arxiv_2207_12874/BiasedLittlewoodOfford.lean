module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Long, Laurentiu Ploscaru, "A bipartite
   version of the Erd\H{o}s $-$ McKay conjecture", arXiv:2207.12874,
   https://arxiv.org/abs/2207.12874v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.LittlewoodOfford

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Biased Littlewood–Offord Anti-Concentration

This module formalizes the biased Bernoulli product cube `biasedBoolCubeMeasure` and the
biased Littlewood–Offord anti-concentration theorem (`\ref{problitoff}`) from Section 2.3
("Probabilistic tools") of Eoin Long and Laurențiu Ploscaru
(`main.tex`, `arXiv:2207.12874v2`).

## Main declarations

- `biasedBoolCubeMeasure`, `biasedBoolCubeMeasure_def`,
  `instIsProbabilityMeasureBiasedBoolCubeMeasure`, `biasedBoolCubeMeasure_singleton`,
  `biasedBoolCubeMeasure_real_singleton`, `iIndepFun_eval_biasedBoolCubeMeasure`,
  `measurePreserving_eval_biasedBoolCubeMeasure`, `biasedBoolCubeMeasure_eval_singleton`,
  `biasedBoolCubeMeasure_real_eval_singleton`,
  `biasedBoolCubeMeasure_half_eq_uniformBoolCubeMeasure`, `hasLaw_of_iIndepFun_bool`:
  biased Bernoulli product cube and its evaluation/law API.
- `biased_littlewood_offord_le`, `biased_littlewood_offord_le_of_iIndepFun`:
  biased Littlewood–Offord anti-concentration bound `O_α(n^{-1/2})`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.12874v2`), Section 2.3,
Theorem `\ref{problitoff}` (lines 329–331).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_12874

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal Topology unitInterval

/-! ### 1. Biased Bernoulli Product Cube -/

section BiasedBoolCube

/-- The product Bernoulli probability measure on `ι → Bool` with coordinate success probabilities
`p : ι → unitInterval`. -/
@[expose] noncomputable def biasedBoolCubeMeasure {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    Measure (ι → Bool) :=
  Measure.pi fun i ↦ bernoulliMeasure true false (p i)

/-- Definitional unfolding of `biasedBoolCubeMeasure`. -/
theorem biasedBoolCubeMeasure_def {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    biasedBoolCubeMeasure p = Measure.pi fun i ↦ bernoulliMeasure true false (p i) :=
  rfl

/-- `biasedBoolCubeMeasure p` is a probability measure on `ι → Bool`. -/
instance instIsProbabilityMeasureBiasedBoolCubeMeasure {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) : IsProbabilityMeasure (biasedBoolCubeMeasure p) := by
  rw [biasedBoolCubeMeasure_def]
  infer_instance

/-- Every vertex `b : ι → Bool` has mass `∏ i, (if b i then toNNReal (p i) else toNNReal (σ (p i)))`
under `biasedBoolCubeMeasure p`. -/
@[simp, grind =]
theorem biasedBoolCubeMeasure_singleton {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (b : ι → Bool) :
    biasedBoolCubeMeasure p {b} =
      ∏ i : ι, if b i then (unitInterval.toNNReal (p i) : ℝ≥0∞)
        else (unitInterval.toNNReal (unitInterval.symm (p i)) : ℝ≥0∞) := by
  rw [biasedBoolCubeMeasure_def, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hbi : b i
  · simp [bernoulliMeasure_apply_of_notMem_of_mem]
  · simp [bernoulliMeasure_apply_of_mem_of_notMem]

/-- Every vertex `b : ι → Bool` has real probability `∏ i, (if b i then (p i : ℝ) else 1 - p i)`
under `biasedBoolCubeMeasure p`. -/
@[simp, grind =]
theorem biasedBoolCubeMeasure_real_singleton {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (b : ι → Bool) :
    (biasedBoolCubeMeasure p).real {b} =
      ∏ i : ι, if b i then (p i : ℝ) else 1 - (p i : ℝ) := by
  rw [measureReal_def, biasedBoolCubeMeasure_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hbi : b i <;> simp

/-- The coordinate projections `b ↦ b i` on `ι → Bool` are mutually independent under
`biasedBoolCubeMeasure p`. -/
theorem iIndepFun_eval_biasedBoolCubeMeasure {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    iIndepFun (fun (i : ι) (b : ι → Bool) ↦ b i) (biasedBoolCubeMeasure p) := by
  rw [biasedBoolCubeMeasure_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Each coordinate evaluation `b ↦ b i` is measure-preserving from `biasedBoolCubeMeasure p`
to `bernoulliMeasure true false (p i)`. -/
theorem measurePreserving_eval_biasedBoolCubeMeasure {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (i : ι) :
    MeasurePreserving (fun b : ι → Bool ↦ b i) (biasedBoolCubeMeasure p)
      (bernoulliMeasure true false (p i)) := by
  rw [biasedBoolCubeMeasure_def]
  exact measurePreserving_eval _ i

/-- Each single-coordinate event `{b | b i = v}` has mass `toNNReal (p i)` (for `v = true`) or
`toNNReal (σ (p i))` (for `v = false`) under `biasedBoolCubeMeasure p`. -/
@[simp]
theorem biasedBoolCubeMeasure_eval_singleton {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (i : ι) (v : Bool) :
    biasedBoolCubeMeasure p {b | b i = v} =
      if v then (unitInterval.toNNReal (p i) : ℝ≥0∞)
      else (unitInterval.toNNReal (unitInterval.symm (p i)) : ℝ≥0∞) := by
  have heq : {b : ι → Bool | b i = v} = (fun b : ι → Bool ↦ b i) ⁻¹' {v} := rfl
  rw [heq, (measurePreserving_eval_biasedBoolCubeMeasure p i).measure_preimage
    (MeasurableSet.singleton v).nullMeasurableSet]
  cases v <;> simp [bernoulliMeasure_apply_of_notMem_of_mem,
    bernoulliMeasure_apply_of_mem_of_notMem]

/-- Each single-coordinate event `{b | b i = v}` has real probability `(p i : ℝ)` (for `v = true`)
or `1 - (p i : ℝ)` (for `v = false`) under `biasedBoolCubeMeasure p`. -/
@[simp]
theorem biasedBoolCubeMeasure_real_eval_singleton {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (i : ι) (v : Bool) :
    (biasedBoolCubeMeasure p).real {b | b i = v} =
      if v then (p i : ℝ) else 1 - (p i : ℝ) := by
  rw [measureReal_def, biasedBoolCubeMeasure_eval_singleton]
  cases v <;> simp

/-- When every coordinate has parameter `1 / 2`, `biasedBoolCubeMeasure` coincides with
`uniformBoolCubeMeasure`. -/
theorem biasedBoolCubeMeasure_half_eq_uniformBoolCubeMeasure {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (hp : ∀ i, (p i : ℝ) = 1 / 2) :
    biasedBoolCubeMeasure p = uniformBoolCubeMeasure ι := by
  rw [biasedBoolCubeMeasure_def, uniformBoolCubeMeasure_def]
  refine congrArg Measure.pi (funext fun i ↦ Measure.ext_iff_singleton.mpr (fun b : Bool ↦ ?_))
  have hpi : (unitInterval.toNNReal (p i) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    have hnn : unitInterval.toNNReal (p i) = (2 : ℝ≥0)⁻¹ := by
      ext; simp [hp i]
    rw [hnn, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  have hsi : (unitInterval.toNNReal (unitInterval.symm (p i)) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    have hnn : unitInterval.toNNReal (unitInterval.symm (p i)) = (2 : ℝ≥0)⁻¹ := by
      ext; simp [hp i]; norm_num
    rw [hnn, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  cases b <;> simp [hpi, hsi, bernoulliMeasure_apply_of_notMem_of_mem,
    bernoulliMeasure_apply_of_mem_of_notMem]

/-- Any family of mutually independent `Bool`-valued random variables `X : ι → Ω → Bool` with
marginals `P.real {ω | X i ω = true} = (p i : ℝ)` has joint law `biasedBoolCubeMeasure p`. -/
theorem hasLaw_of_iIndepFun_bool {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → Bool}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_ind : iIndepFun X P)
    (p : ι → unitInterval) (hp : ∀ i, P.real {ω | X i ω = true} = (p i : ℝ)) :
    HasLaw (fun ω i ↦ X i ω) (biasedBoolCubeMeasure p) P := by
  rw [biasedBoolCubeMeasure_def]
  refine hX_ind.hasLaw_pi fun i ↦ ?_
  have hprob_map : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas i)).mpr inferInstance
  have hm_true : (P.map (X i)) {true} = (unitInterval.toNNReal (p i) : ℝ≥0∞) := by
    rw [Measure.map_apply_of_aemeasurable (hX_meas i) (measurableSet_singleton true)]
    have hpre : X i ⁻¹' {true} = {ω | X i ω = true} := rfl
    rw [hpre, ← ofReal_measureReal, hp i,
      show ENNReal.ofReal (p i : ℝ) = (unitInterval.toNNReal (p i) : ℝ≥0∞) from by
        rw [← ENNReal.ofReal_coe_nnreal]; rfl]
  refine ⟨hX_meas i, eq_bernoulliMeasure ?_ ?_ ?_ ?_⟩
  · intro s _ htrue hfalse
    have hs : s = Set.univ := by
      ext b; cases b <;> simp [htrue, hfalse]
    rw [hs, measure_univ]
  · intro s _ htrue hfalse
    have hs_eq : s = {true} := by
      ext b; cases b <;> simp [htrue, hfalse]
    rw [hs_eq, hm_true]
  · intro s _ htrue hfalse
    have hs_eq : s = {false} := by
      ext b; cases b <;> simp [htrue, hfalse]
    have hcomp : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
    have hnn_sub : (1 : ℝ≥0) - unitInterval.toNNReal (p i) =
        unitInterval.toNNReal (unitInterval.symm (p i)) :=
      tsub_eq_of_eq_add_rev (unitInterval.toNNReal_add_toNNReal_symm (p i)).symm
    rw [hs_eq, hcomp, measure_compl (measurableSet_singleton true) (measure_ne_top _ _),
      measure_univ, hm_true, ← ENNReal.coe_one, ← ENNReal.coe_sub, hnn_sub]
  · intro s _ htrue hfalse
    have hs : s = ∅ := by
      ext b; cases b <;> simp [htrue, hfalse]
    rw [hs, measure_empty]

end BiasedBoolCube

/-! ### 2. Biased Littlewood–Offord Theorem (`\ref{problitoff}`) -/

section BiasedLittlewoodOfford

private lemma one_coord_coupling_eq {pI pB pR p : unitInterval}
    (hp : (p : ℝ) = (pI : ℝ) * (pB : ℝ) + (1 - (pI : ℝ)) * (pR : ℝ)) :
    (((bernoulliMeasure true false pI).prod (bernoulliMeasure true false pR)).prod
        (bernoulliMeasure true false pB)).map
      (fun q : (Bool × Bool) × Bool ↦ if q.1.1 then q.2 else q.1.2) =
      bernoulliMeasure true false p := by
  let μ := ((bernoulliMeasure true false pI).prod (bernoulliMeasure true false pR)).prod
    (bernoulliMeasure true false pB)
  have htrue_set : (fun q : (Bool × Bool) × Bool ↦ if q.1.1 then q.2 else q.1.2) ⁻¹' {true} =
      ({true} ×ˢ Set.univ) ×ˢ {true} ∪ ({false} ×ˢ {true}) ×ˢ Set.univ := by
    ext ⟨⟨i, r⟩, b⟩
    cases i <;> cases r <;> cases b <;> simp
  have hdisj : Disjoint (({true} ×ˢ (Set.univ : Set Bool)) ×ˢ ({true} : Set Bool))
      (({false} ×ˢ ({true} : Set Bool)) ×ˢ (Set.univ : Set Bool)) := by
    rw [Set.disjoint_left]
    rintro ⟨⟨i, r⟩, b⟩ ⟨⟨hi, _⟩, _⟩ ⟨⟨hi', _⟩, _⟩
    simp_all
  have hnn_eq : unitInterval.toNNReal pI * unitInterval.toNNReal pB +
      unitInterval.toNNReal (unitInterval.symm pI) * unitInterval.toNNReal pR =
      unitInterval.toNNReal p := by
    ext
    simpa [unitInterval.coe_symm_eq] using hp.symm
  have hm_true : μ.map (fun q : (Bool × Bool) × Bool ↦ if q.1.1 then q.2 else q.1.2) {true} =
      (unitInterval.toNNReal p : ℝ≥0∞) := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton true), htrue_set,
      measure_union hdisj MeasurableSet.of_discrete]
    simp only [μ, Measure.prod_prod, measure_univ, mul_one]
    rw [bernoulliMeasure_apply_of_mem_of_notMem pI (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_apply_of_mem_of_notMem pB (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_apply_of_notMem_of_mem pI (measurableSet_singleton false) (by simp) rfl,
      bernoulliMeasure_apply_of_mem_of_notMem pR (measurableSet_singleton true) rfl (by simp),
      ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add, hnn_eq]
  refine Measure.ext_iff_singleton.mpr fun v ↦ ?_
  cases v
  · have hcomp : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
    have hprob : IsProbabilityMeasure
        (μ.map (fun q : (Bool × Bool) × Bool ↦ if q.1.1 then q.2 else q.1.2)) :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
    have hnn_sub : (1 : ℝ≥0) - unitInterval.toNNReal p =
        unitInterval.toNNReal (unitInterval.symm p) :=
      tsub_eq_of_eq_add_rev (unitInterval.toNNReal_add_toNNReal_symm p).symm
    rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl,
      hcomp, measure_compl (measurableSet_singleton true) (measure_ne_top _ _), measure_univ,
      hm_true, ← ENNReal.coe_one, ← ENNReal.coe_sub, hnn_sub]
  · rw [hm_true,
      bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)]

private lemma coupling_law_eq {ι : Type*} [Fintype ι] (pI pB : unitInterval)
    (pR p : ι → unitInterval)
    (hp : ∀ i, (p i : ℝ) = (pI : ℝ) * (pB : ℝ) + (1 - (pI : ℝ)) * (pR i : ℝ)) :
    let μI := biasedBoolCubeMeasure (fun _ : ι ↦ pI)
    let μR := biasedBoolCubeMeasure pR
    let μB := biasedBoolCubeMeasure (fun _ : ι ↦ pB)
    ((μI.prod μR).prod μB).map
        (fun q : ((ι → Bool) × (ι → Bool)) × (ι → Bool) ↦
          fun i ↦ if q.1.1 i then q.2 i else q.1.2 i) =
      biasedBoolCubeMeasure p := by
  intro μI μR μB
  let νI := fun _ : ι ↦ bernoulliMeasure true false pI
  let νR := fun i : ι ↦ bernoulliMeasure true false (pR i)
  let νB := fun _ : ι ↦ bernoulliMeasure true false pB
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow Bool Bool ι
  let e2 := MeasurableEquiv.arrowProdEquivProdArrow (Bool × Bool) Bool ι
  have hm1 : MeasurePreserving e1 (Measure.pi fun i ↦ (νI i).prod (νR i)) (μI.prod μR) := by
    dsimp only [μI, μR]
    rw [biasedBoolCubeMeasure_def, biasedBoolCubeMeasure_def]
    exact measurePreserving_arrowProdEquivProdArrow Bool Bool ι νI νR
  have hm2 : MeasurePreserving e2
      (Measure.pi fun i ↦ ((νI i).prod (νR i)).prod (νB i))
      ((Measure.pi fun i ↦ (νI i).prod (νR i)).prod μB) := by
    dsimp only [μB]
    rw [biasedBoolCubeMeasure_def]
    exact measurePreserving_arrowProdEquivProdArrow (Bool × Bool) Bool ι
      (fun i ↦ (νI i).prod (νR i)) νB
  have hmProd : ((Measure.pi fun i ↦ (νI i).prod (νR i)).prod μB).map (Prod.map e1 id) =
      (μI.prod μR).prod μB := by
    rw [← Measure.map_prod_map _ _ e1.measurable measurable_id, hm1.map_eq, Measure.map_id]
  let Φ : ((ι → Bool) × (ι → Bool)) × (ι → Bool) → (ι → Bool) :=
    fun q i ↦ if q.1.1 i then q.2 i else q.1.2 i
  have hcomp : Φ ∘ Prod.map e1 id ∘ e2 =
      fun f (i : ι) ↦ if (f i).1.1 then (f i).2 else (f i).1.2 := by
    ext f i
    simp [Φ, e1, e2, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  have hm_prod_id : Measurable (Prod.map (⇑e1) (id : (ι → Bool) → (ι → Bool))) :=
    e1.measurable.prodMap measurable_id
  rw [← hmProd, Measure.map_map Measurable.of_discrete hm_prod_id,
    ← hm2.map_eq, Measure.map_map (Measurable.of_discrete.comp hm_prod_id) e2.measurable,
    Function.comp_assoc, hcomp,
    Measure.pi_map_pi (f := fun (_ : ι) (q : (Bool × Bool) × Bool) ↦ if q.1.1 then q.2 else q.1.2)
      (fun _ ↦ Measurable.of_discrete.aemeasurable),
    biasedBoolCubeMeasure_def]
  exact congrArg Measure.pi (funext fun i ↦ one_coord_coupling_eq (hp i))

private lemma biasedBoolCubeMeasure_count_le_chebyshev {ι : Type*} [Fintype ι] [Nonempty ι]
    (q : unitInterval) (hq : 0 < (q : ℝ)) :
    (biasedBoolCubeMeasure (fun _ : ι ↦ q)).real
        {b : ι → Bool | (#{i : ι | b i = true} : ℝ) ≤
          ((q : ℝ) / 2) * (Fintype.card ι : ℝ)} ≤
      4 / ((q : ℝ) * (Fintype.card ι : ℝ)) := by
  let μ := biasedBoolCubeMeasure (fun _ : ι ↦ q)
  let Y : ι → (ι → Bool) → ℝ := fun i b ↦ if b i then 1 else 0
  let K : (ι → Bool) → ℝ := fun b ↦ ∑ i : ι, Y i b
  have hY_mem : ∀ i : ι, MemLp (Y i) 2 μ := fun i ↦
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2
      Integrable.of_finite
  have hK_eq : K = ∑ i : ι, Y i := by
    ext b; simp [K]
  have hK_mem : MemLp K 2 μ := by
    rw [hK_eq]
    simp
  have hY_int : ∀ i : ι, ∫ b, Y i b ∂μ = (q : ℝ) := fun i ↦ by
    have hmp := measurePreserving_eval_biasedBoolCubeMeasure (fun _ : ι ↦ q) i
    let f : Bool → ℝ := fun t ↦ if t then (1 : ℝ) else 0
    have hf : AEStronglyMeasurable f (bernoulliMeasure true false q) :=
      Measurable.of_discrete.aestronglyMeasurable
    have hcalc : ∫ b, f (b i) ∂μ = ∫ t, f t ∂bernoulliMeasure true false q := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
        (by rw [hmp.map_eq]; exact hf)]
    change ∫ b, f (b i) ∂μ = (q : ℝ)
    rw [hcalc, integral_bernoulliMeasure]
    simp [f]
  have hK_int : μ[K] = (Fintype.card ι : ℝ) * (q : ℝ) := by
    rw [show μ[K] = ∫ b, ∑ i : ι, Y i b ∂μ from rfl,
      integral_finsetSum Finset.univ (fun i _ ↦ (hY_mem i).integrable one_le_two)]
    simp [hY_int]
  have hY_var : ∀ i : ι, Var[Y i; μ] ≤ (q : ℝ) := fun i ↦ by
    refine (variance_le_expectation_sq Measurable.of_discrete.aestronglyMeasurable).trans ?_
    have hsq : (Y i) ^ 2 = Y i := by
      ext b; dsimp [Y]; split_ifs <;> norm_num
    rw [hsq]
    exact (hY_int i).le
  have hY_ind : Set.Pairwise ((Finset.univ : Finset ι) : Set ι) (fun i j ↦ Y i ⟂ᵢ[μ] Y j) := by
    have hind : iIndepFun Y μ :=
      (iIndepFun_eval_biasedBoolCubeMeasure (fun _ : ι ↦ q)).comp
        (fun _ (t : Bool) ↦ if t then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)
    exact fun i _ j _ hij ↦ hind.indepFun hij
  have hK_var : Var[K; μ] ≤ (Fintype.card ι : ℝ) * (q : ℝ) := by
    rw [hK_eq, IndepFun.variance_sum (fun i _ ↦ hY_mem i) hY_ind]
    calc ∑ i : ι, Var[Y i; μ]
        ≤ ∑ _i : ι, (q : ℝ) := Finset.sum_le_sum fun i _ ↦ hY_var i
      _ = (Fintype.card ι : ℝ) * (q : ℝ) := by simp
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : 0 < ((q : ℝ) / 2) * (Fintype.card ι : ℝ) := by positivity
  have hcheb := meas_ge_le_variance_div_sq hK_mem hc_pos
  have hsub : {b : ι → Bool | (#{i : ι | b i = true} : ℝ) ≤
      ((q : ℝ) / 2) * (Fintype.card ι : ℝ)} ⊆
      {b : ι → Bool | ((q : ℝ) / 2) * (Fintype.card ι : ℝ) ≤ |K b - μ[K]|} := by
    intro b hb
    simp only [Set.mem_ofPred_eq] at hb ⊢
    have hKb : K b = (#{i : ι | b i = true} : ℝ) := by
      simp [K, Y, Finset.sum_boole]
    rw [hKb, hK_int, abs_of_nonpos (by linarith)]
    linarith
  have hle_real : μ.real {b : ι → Bool | (#{i : ι | b i = true} : ℝ) ≤
      ((q : ℝ) / 2) * (Fintype.card ι : ℝ)} ≤
      Var[K; μ] / (((q : ℝ) / 2) * (Fintype.card ι : ℝ)) ^ 2 :=
    (measureReal_mono hsub).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg K μ) (sq_nonneg _))))
  refine hle_real.trans ?_
  have hden_pos : 0 < (((q : ℝ) / 2) * (Fintype.card ι : ℝ)) ^ 2 := sq_pos_of_pos hc_pos
  calc Var[K; μ] / (((q : ℝ) / 2) * (Fintype.card ι : ℝ)) ^ 2
      ≤ ((Fintype.card ι : ℝ) * (q : ℝ)) / (((q : ℝ) / 2) * (Fintype.card ι : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right hK_var hden_pos.le
    _ = 4 / ((q : ℝ) * (Fintype.card ι : ℝ)) := by
        have hqne : (q : ℝ) ≠ 0 := hq.ne'
        have hnne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
        norm_num

/-- **Biased Littlewood–Offord Theorem** on the product Bernoulli cube `biasedBoolCubeMeasure p`:
for `α ∈ (0, 1 / 2]`, there exists `C > 0` depending only on `α` such that for any nonempty
finite index type `ι`, any nonzero real coefficients `a : ι → ℝ`, any probabilities
`p : ι → unitInterval` in `[α, 1 - α]`, and any target `x : ℝ`,
`P(∑ i, a i * b i = x) ≤ C * (#ι) ^ (-1/2)`. -/
theorem biased_littlewood_offord_le (α : ℝ) (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 2) :
    ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) (p : ι → unitInterval),
      (∀ i, a i ≠ 0) → (∀ i, α ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ 1 - α) → ∀ x : ℝ,
        (biasedBoolCubeMeasure p).real {b : ι → Bool | (∑ i, if b i then a i else 0) = x} ≤
          C * (Fintype.card ι : ℝ) ^ (-(1 / 2 : ℝ)) := by
  refine ⟨2 / α + 1 / Real.sqrt α, by positivity, fun {ι} _ _ a p ha hp x ↦ ?_⟩
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge_one : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hrpow : ((Fintype.card ι : ℝ) ^ (-(1 / 2 : ℝ))) = 1 / Real.sqrt (Fintype.card ι) := by
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hrpow]
  rcases eq_or_lt_of_le hα₁ with rfl | hα_lt
  · have hp_half : ∀ i, (p i : ℝ) = 1 / 2 := fun i ↦ by linarith [(hp i).1, (hp i).2]
    rw [biasedBoolCubeMeasure_half_eq_uniformBoolCubeMeasure p hp_half]
    have ha_ne : a ≠ 0 := by
      intro h0
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact ha i₀ (congrFun h0 i₀)
    have hsupp : (Function.support a).ncard = Fintype.card ι := by
      have hs : Function.support a = Set.univ := by
        ext i; simp [Function.mem_support, ha i]
      rw [hs, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hlo := littlewood_offord_real_le ha_ne x
    rw [hsupp] at hlo
    refine hlo.trans ?_
    have hC_ge_one : (1 : ℝ) ≤ 2 / (1 / 2 : ℝ) + 1 / Real.sqrt (1 / 2 : ℝ) := by
      have hsq : 0 < 1 / Real.sqrt (1 / 2 : ℝ) := by positivity
      linarith
    calc 1 / Real.sqrt (Fintype.card ι)
        = 1 * (1 / Real.sqrt (Fintype.card ι)) := (one_mul _).symm
      _ ≤ (2 / (1 / 2 : ℝ) + 1 / Real.sqrt (1 / 2 : ℝ)) * (1 / Real.sqrt (Fintype.card ι)) :=
          mul_le_mul_of_nonneg_right hC_ge_one (by positivity)
  · let pI : unitInterval := ⟨2 * α, by constructor <;> linarith⟩
    let pB : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    have hdenom_pos : 0 < 1 - 2 * α := sub_pos.mpr (by linarith)
    let pR : ι → unitInterval := fun i ↦ ⟨((p i : ℝ) - α) / (1 - 2 * α), by
      constructor
      · exact div_nonneg (sub_nonneg.mpr (hp i).1) hdenom_pos.le
      · rw [div_le_one hdenom_pos]
        linarith [(hp i).2]⟩
    have hcoup : ∀ i, (p i : ℝ) = (pI : ℝ) * (pB : ℝ) + (1 - (pI : ℝ)) * (pR i : ℝ) := fun i ↦ by
      simp only [pI, pB, pR]
      have hne : 1 - 2 * α ≠ 0 := hdenom_pos.ne'
      field_simp
      ring
    let μI := biasedBoolCubeMeasure (fun _ : ι ↦ pI)
    let μR := biasedBoolCubeMeasure pR
    let μB := biasedBoolCubeMeasure (fun _ : ι ↦ pB)
    let Φ : ((ι → Bool) × (ι → Bool)) × (ι → Bool) → (ι → Bool) :=
      fun q i ↦ if q.1.1 i then q.2 i else q.1.2 i
    let S : Set (ι → Bool) := {b : ι → Bool | (∑ i, if b i then a i else 0) = x}
    have hlaw : ((μI.prod μR).prod μB).map Φ = biasedBoolCubeMeasure p :=
      coupling_law_eq pI pB pR p hcoup
    have hE_eq : (biasedBoolCubeMeasure p) S = ((μI.prod μR).prod μB) (Φ ⁻¹' S) := by
      rw [← hlaw, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have hμB_eq : μB = uniformBoolCubeMeasure ι :=
      biasedBoolCubeMeasure_half_eq_uniformBoolCubeMeasure (fun _ ↦ pB) fun _ ↦ rfl
    let badI : Set (ι → Bool) :=
      {b : ι → Bool | (#{i : ι | b i = true} : ℝ) ≤ α * (Fintype.card ι : ℝ)}
    have hbadI_meas : MeasurableSet badI := MeasurableSet.of_discrete
    have hcond_bound : ∀ z : (ι → Bool) × (ι → Bool),
        μB (Prod.mk z ⁻¹' (Φ ⁻¹' S)) ≤
          badI.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1 +
            ENNReal.ofReal (1 / Real.sqrt (α * (Fintype.card ι : ℝ))) := by
      rintro ⟨bI, bR⟩
      by_cases hI : bI ∈ badI
      · rw [Set.indicator_of_mem hI]
        exact le_add_of_le_of_nonneg prob_le_one (by positivity)
      · rw [Set.indicator_of_notMem hI, zero_add]
        simp only [badI, Set.mem_ofPred_eq, not_le] at hI
        let v : ι → ℝ := fun i ↦ if bI i then a i else 0
        let c : ℝ := ∑ i, if !bI i && bR i then a i else 0
        have hpre_slice : Prod.mk (bI, bR) ⁻¹' (Φ ⁻¹' S) =
            {B : ι → Bool | (∑ i, if B i then v i else 0) = x - c} := by
          ext B
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Φ, S]
          have hsum_split : (∑ i, if (if bI i then B i else bR i) then a i else 0) =
              (∑ i, if B i then v i else 0) + c := by
            dsimp only [c]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            cases hIi : bI i <;> cases hBi : B i <;> cases hRi : bR i <;> simp [v, hIi]
          rw [hsum_split, eq_sub_iff_add_eq]
        have hsupp_eq : (Function.support v).ncard = #{i : ι | bI i = true} := by
          rw [← Set.ncard_coe_finset]
          congr 1
          ext i
          cases hIi : bI i <;> simp [v, Function.mem_support, hIi, ha i]
        have hlo := littlewood_offord_real_le_inv_sqrt_add_one v (x - c)
        rw [← hμB_eq, ← hpre_slice, hsupp_eq] at hlo
        have hsqrt_le : 1 / Real.sqrt ((#{i : ι | bI i = true} : ℝ) + 1) ≤
            1 / Real.sqrt (α * (Fintype.card ι : ℝ)) := by
          refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) ?_
          exact Real.sqrt_le_sqrt (by linarith)
        rw [← ofReal_measureReal (measure_ne_top μB _)]
        exact ENNReal.ofReal_le_ofReal (hlo.trans hsqrt_le)
    have hprod_eq : ((μI.prod μR).prod μB) (Φ ⁻¹' S) =
        ∫⁻ z : (ι → Bool) × (ι → Bool), μB (Prod.mk z ⁻¹' (Φ ⁻¹' S)) ∂(μI.prod μR) :=
      Measure.prod_apply MeasurableSet.of_discrete
    have hlintegral_le :
        ((μI.prod μR).prod μB) (Φ ⁻¹' S) ≤
          μI badI + ENNReal.ofReal (1 / Real.sqrt (α * (Fintype.card ι : ℝ))) := by
      rw [hprod_eq]
      calc ∫⁻ z : (ι → Bool) × (ι → Bool), μB (Prod.mk z ⁻¹' (Φ ⁻¹' S)) ∂(μI.prod μR)
          ≤ ∫⁻ z : (ι → Bool) × (ι → Bool),
              (badI.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1 +
                ENNReal.ofReal (1 / Real.sqrt (α * (Fintype.card ι : ℝ)))) ∂(μI.prod μR) :=
            lintegral_mono hcond_bound
        _ = (∫⁻ z : (ι → Bool) × (ι → Bool),
              badI.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1 ∂(μI.prod μR)) +
              ENNReal.ofReal (1 / Real.sqrt (α * (Fintype.card ι : ℝ))) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        _ = μI badI + ENNReal.ofReal (1 / Real.sqrt (α * (Fintype.card ι : ℝ))) := by
            congr 1
            have hind_eq : (fun z : (ι → Bool) × (ι → Bool) ↦
                badI.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1) =
                (badI ×ˢ (Set.univ : Set (ι → Bool))).indicator 1 := by
              ext ⟨bI, bR⟩
              by_cases hI : bI ∈ badI <;> simp [hI]
            rw [hind_eq, lintegral_indicator_one (hbadI_meas.prod MeasurableSet.univ),
              Measure.prod_prod, measure_univ, mul_one]
    have hreal_le : (biasedBoolCubeMeasure p).real S ≤
        μI.real badI + 1 / Real.sqrt (α * (Fintype.card ι : ℝ)) := by
      rw [measureReal_def, hE_eq]
      have htop : μI badI + ENNReal.ofReal (1 / Real.sqrt (α * (Fintype.card ι : ℝ))) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨measure_ne_top μI badI, ENNReal.ofReal_ne_top⟩
      have htoReal := ENNReal.toReal_mono htop hlintegral_le
      rw [ENNReal.toReal_add (measure_ne_top μI badI) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at htoReal
      exact htoReal
    have hcheb : μI.real badI ≤ 2 / (α * (Fintype.card ι : ℝ)) := by
      have hpI_pos : 0 < (pI : ℝ) := by dsimp [pI]; positivity
      have hcheb_raw := biasedBoolCubeMeasure_count_le_chebyshev (ι := ι) pI hpI_pos
      have hpI_val : (pI : ℝ) = 2 * α := rfl
      rw [hpI_val] at hcheb_raw
      have hbadI_eq : badI = {b : ι → Bool | (#{i : ι | b i = true} : ℝ) ≤
          2 * α / 2 * (Fintype.card ι : ℝ)} := by
        ext b; simp [badI, mul_div_cancel_left₀]
      have hnum : 4 / (2 * α * (Fintype.card ι : ℝ)) = 2 / (α * (Fintype.card ι : ℝ)) := by
        field_simp; norm_num
      rwa [← hbadI_eq, hnum] at hcheb_raw
    have hinv_le : 1 / (Fintype.card ι : ℝ) ≤ 1 / Real.sqrt (Fintype.card ι) := by
      refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn_pos) ?_
      rw [Real.sqrt_le_iff]
      exact ⟨hn_pos.le, by nlinarith⟩
    have hterm1 : 2 / (α * (Fintype.card ι : ℝ)) ≤ (2 / α) * (1 / Real.sqrt (Fintype.card ι)) := by
      calc 2 / (α * (Fintype.card ι : ℝ))
          = (2 / α) * (1 / (Fintype.card ι : ℝ)) := by ring
        _ ≤ (2 / α) * (1 / Real.sqrt (Fintype.card ι)) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
    have hterm2 : 1 / Real.sqrt (α * (Fintype.card ι : ℝ)) =
        (1 / Real.sqrt α) * (1 / Real.sqrt (Fintype.card ι)) := by
      rw [Real.sqrt_mul hα₀.le]
      ring
    calc (biasedBoolCubeMeasure p).real S
        ≤ μI.real badI + 1 / Real.sqrt (α * (Fintype.card ι : ℝ)) := hreal_le
      _ ≤ 2 / (α * (Fintype.card ι : ℝ)) + 1 / Real.sqrt (α * (Fintype.card ι : ℝ)) :=
          add_le_add_left hcheb _
      _ ≤ (2 / α) * (1 / Real.sqrt (Fintype.card ι)) +
            (1 / Real.sqrt α) * (1 / Real.sqrt (Fintype.card ι)) :=
          add_le_add hterm1 hterm2.le
      _ = (2 / α + 1 / Real.sqrt α) * (1 / Real.sqrt (Fintype.card ι)) := by ring

/-- **Biased Littlewood–Offord Theorem** for an arbitrary family of mutually independent
`Bool`-valued random variables `X : ι → Ω → Bool` on a probability space `(Ω, P)` with
`P(X i = true) = p i ∈ [α, 1 - α]`. -/
theorem biased_littlewood_offord_le_of_iIndepFun (α : ℝ) (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 2) :
    ∃ C > 0, ∀ {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      [Fintype ι] [Nonempty ι] (X : ι → Ω → Bool) (a : ι → ℝ) (p : ι → unitInterval),
      (∀ i, AEMeasurable (X i) P) → iIndepFun X P →
      (∀ i, a i ≠ 0) → (∀ i, α ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ 1 - α) →
      (∀ i, P.real {ω | X i ω = true} = (p i : ℝ)) → ∀ x : ℝ,
        P.real {ω | (∑ i, if X i ω then a i else 0) = x} ≤
          C * (Fintype.card ι : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := biased_littlewood_offord_le α hα₀ hα₁
  refine ⟨C, hC_pos, fun {Ω ι} _ {P} _ _ _ X a p hX_meas hX_ind ha hp hpX x ↦ ?_⟩
  have hlaw := hasLaw_of_iIndepFun_bool hX_meas hX_ind p hpX
  have heq : P.real {ω | (∑ i, if X i ω then a i else 0) = x} =
      (biasedBoolCubeMeasure p).real {b : ι → Bool | (∑ i, if b i then a i else 0) = x} :=
    hlaw.measureReal_eq (p := fun b : ι → Bool ↦ (∑ i, if b i then a i else 0) = x)
      MeasurableSet.of_discrete
  rw [heq]
  exact hC a p ha hp x

end BiasedLittlewoodOfford

end Papers.arxiv_2207_12874
