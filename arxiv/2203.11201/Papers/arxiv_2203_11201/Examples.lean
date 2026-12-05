module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoze Wu, Aleksandar Zeljić, Guy Katz,
   Clark Barrett, "Efficient Neural Network Analysis with Sum-of-Infeasibilities",
   arXiv:2203.11201 (v1), https://arxiv.org/abs/2203.11201. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11201.MLPSpecBridge

/-!
# Concrete Residual Network Witnesses and Boundary Checks

Provides non-vacuous concrete instantiations of the formalization on a 4-neuron, 3-layer residual
ReLU network `resNet` (with skip connections `0 → 2` and `1 → 3`), together with a negative
boundary check on `reluTriangle` (see `MLPSpecBridge.lean` for the `TauCeti.Neuromanifold.MLPSpec`
embedding and depth-2 `MLPSpec` witness):
1. A satisfiable query `resQuerySat` where the Planet relaxation has an assignment with
   `0 < soiFun`, while an exact counterexample attains `phaseCostFun = 0` and falsifies
   `resQuerySat.prop.Holds`.
2. An unsatisfiable query `resQueryUnsat` where `PlanetSat` holds at root bounds (proving
   incompleteness of unbranched Planet relaxation), while splitting on a crossing ReLU neuron
   renders both branches `PlanetUnsat` so `completeSearch` returns `none` and proves
   `resQueryUnsat.IsUnsat ∧ resQueryUnsat.prop.Holds`.
3. A closed-negation LP query `resQueryClosedUnsat` whose branch Planet feasible sets are compact
   (`isCompact_planetModels_resQueryClosedUnsat`), instantiating
   `completeSearchWithDeepSoI_iff_isSat` directly with `deepSoISolve`, `compactOptSat`,
   `pseudoImpactRun`, and `selectBranchRelu`
   (`resQueryClosedUnsat_verified_by_completeSearchWithDeepSoI`).
4. A negative boundary witness `not_reluTriangle_of_pos_interval` confirming why `reluTriangle`
   requires `l ≤ 0 ≤ u` and why `planetNeuronRel` branches piecewise for fixed intervals.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_11201

open scoped BigOperators
open VerificationQuery

/-! ### 1. Concrete 3-Layer Residual ReLU Network: SAT and UNSAT Witnesses -/

section ResidualExamples

/-- A 4-neuron, 3-layer residual ReLU network on `Fin 4`:
- neuron `0` (`L_0`): input `x`
- neuron `1` (`L_1`): hidden ReLU `1^b = x`, `1^a = ReLU(x)`
- neuron `2` (`L_2`): hidden ReLU with skip connection `0 → 2`, `2^b = x - 1/2`,
  `2^a = ReLU(x - 1/2)`
- neuron `3` (`L_3`): output with skip connection `1 → 3` and `2 → 3`, `y = 1^a - 2 * 2^a`. -/
noncomputable def resNet : ReluNetwork (Fin 4) where
  depth := 3
  depthPos := by decide
  layer i := i
  weight i j :=
    match i, j with
    | 1, 0 => 1
    | 2, 0 => 1
    | 3, 1 => 1
    | 3, 2 => -2
    | _, _ => 0
  bias i :=
    match i with
    | 2 => -(1 / 2)
    | _ => 0

/-- First hidden ReLU neuron of `resNet` (`1^b = x`). -/
def resNeuron1 : resNet.ReluNeuron := ⟨1, by decide, by decide⟩

/-- Second hidden ReLU neuron of `resNet` (`2^b = x - 1/2`, with skip connection `0 → 2`). -/
def resNeuron2 : resNet.ReluNeuron := ⟨2, by decide, by decide⟩

private lemma resNet_relu_cases (r : resNet.ReluNeuron) : r = resNeuron1 ∨ r = resNeuron2 := by
  rcases r with ⟨rval, hnr⟩
  have h0 : rval ≠ 0 := hnr.1
  have h3 : rval ≠ 3 := hnr.2
  fin_cases rval
  · exact absurd rfl h0
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd rfl h3

/-- Crossing interval bounds `1^b ∈ [-1, 1]` and `2^b ∈ [-3/2, 1/2]` on `resNet`. -/
noncomputable def resBounds : NeuronBounds resNet where
  lower r := if r.1 = 1 then -1 else -(3 / 2)
  upper r := if r.1 = 1 then 1 else 1 / 2
  lower_le_upper r := by
    rcases resNet_relu_cases r with rfl | rfl
    · simp [resNeuron1]
    · simp [resNeuron2]; norm_num

lemma resBounds_unfixed_1 : resBounds.IsUnfixed resNeuron1 := by
  rw [NeuronBounds.isUnfixed_def]
  simp [resBounds, resNeuron1]

lemma resBounds_unfixed_2 : resBounds.IsUnfixed resNeuron2 := by
  rw [NeuronBounds.isUnfixed_def]
  simp [resBounds, resNeuron2]

/-- SAT verification query on `resNet`: input `x ∈ [-1, 1]`, property `y ≤ 1/4` (falsified at
`x = 1/2` where `y = 1/2`). -/
noncomputable def resQuerySat : VerificationQuery resNet where
  prop :=
    { pin := fun x ↦ -1 ≤ x ⟨0, by decide⟩ ∧ x ⟨0, by decide⟩ ≤ 1
      pout := fun y ↦ y ⟨3, by decide⟩ ≤ 1 / 4 }

/-- UNSAT verification query on `resNet`: input `x ∈ [-1, 1]`, property `y ≤ 5/8` (valid because
`ReLU(x) - 2 * ReLU(x - 1/2) ≤ 1/2` on `[-1, 1]`, though Planet relaxation at root allows
`y = 3/4`). -/
noncomputable def resQueryUnsat : VerificationQuery resNet where
  prop :=
    { pin := fun x ↦ -1 ≤ x ⟨0, by decide⟩ ∧ x ⟨0, by decide⟩ ≤ 1
      pout := fun y ↦ y ⟨3, by decide⟩ ≤ 5 / 8 }

private lemma resNet_sum_1 (f : Fin 4 → ℝ) :
    resNet.bias 1 + ∑ j : Fin 4, (if resNet.layer j < resNet.layer 1 then
      resNet.weight 1 j * f j else 0) = f 0 := by
  rw [Fin.sum_univ_four]
  simp only [show resNet.bias 1 = 0 from rfl,
    show resNet.layer 0 < resNet.layer 1 by decide,
    show ¬ (resNet.layer 1 < resNet.layer 1) by decide,
    show ¬ (resNet.layer 2 < resNet.layer 1) by decide,
    show ¬ (resNet.layer 3 < resNet.layer 1) by decide, ↓reduceIte,
    show resNet.weight 1 0 = 1 from rfl,
    one_mul, add_zero, zero_add]

private lemma resNet_sum_2 (f : Fin 4 → ℝ) :
    resNet.bias 2 + ∑ j : Fin 4, (if resNet.layer j < resNet.layer 2 then
      resNet.weight 2 j * f j else 0) = f 0 - 1 / 2 := by
  rw [Fin.sum_univ_four]
  simp only [show resNet.bias 2 = -(1 / 2) from rfl,
    show resNet.layer 0 < resNet.layer 2 by decide,
    show resNet.layer 1 < resNet.layer 2 by decide,
    show ¬ (resNet.layer 2 < resNet.layer 2) by decide,
    show ¬ (resNet.layer 3 < resNet.layer 2) by decide, ↓reduceIte,
    show resNet.weight 2 0 = 1 from rfl, show resNet.weight 2 1 = 0 from rfl,
    one_mul, zero_mul, add_zero]
  ring

private lemma resNet_sum_3 (f : Fin 4 → ℝ) :
    resNet.bias 3 + ∑ j : Fin 4, (if resNet.layer j < resNet.layer 3 then
      resNet.weight 3 j * f j else 0) = f 1 - 2 * f 2 := by
  rw [Fin.sum_univ_four]
  simp only [show resNet.bias 3 = 0 from rfl,
    show resNet.layer 0 < resNet.layer 3 by decide,
    show resNet.layer 1 < resNet.layer 3 by decide,
    show resNet.layer 2 < resNet.layer 3 by decide,
    show ¬ (resNet.layer 3 < resNet.layer 3) by decide, ↓reduceIte,
    show resNet.weight 3 0 = 0 from rfl, show resNet.weight 3 1 = 1 from rfl,
    show resNet.weight 3 2 = -2 from rfl,
    one_mul, zero_mul, zero_add, add_zero]
  ring

private lemma resQuery_affine_eq {α : Assignment resNet} (haff : AffineHolds resNet α) :
    preVal resNet α 1 (by decide) = inputOf resNet α ⟨0, by decide⟩ ∧
    preVal resNet α 2 (by decide) = inputOf resNet α ⟨0, by decide⟩ - 1 / 2 ∧
    outputOf resNet α ⟨3, by decide⟩ =
      postVal resNet α 1 - 2 * postVal resNet α 2 := by
  have h1 := haff 1 (by decide)
  have h2 := haff 2 (by decide)
  have h3 := haff 3 (by decide)
  rw [resNet_sum_1] at h1
  rw [resNet_sum_2] at h2
  rw [resNet_sum_3] at h3
  have hp0 : postVal resNet α 0 = inputOf resNet α ⟨0, by decide⟩ :=
    postVal_of_not_isOutput resNet α (by decide)
  have ho3 : outputOf resNet α ⟨3, by decide⟩ = preVal resNet α 3 (by decide) := rfl
  exact ⟨h1.trans hp0, h2.trans (by rw [hp0]), ho3.trans h3⟩

private lemma resNet_evalPre_1 (x : resNet.InputNeuron → ℝ) :
    resNet.evalPre x 1 = x ⟨0, by decide⟩ := by
  rw [ReluNetwork.evalPre_def, resNet_sum_1]
  exact ReluNetwork.evalPost_of_isInput resNet x (n := 0) rfl

private lemma resNet_evalPre_2 (x : resNet.InputNeuron → ℝ) :
    resNet.evalPre x 2 = x ⟨0, by decide⟩ - 1 / 2 := by
  rw [ReluNetwork.evalPre_def, resNet_sum_2]
  rw [ReluNetwork.evalPost_of_isInput resNet x (n := 0) rfl]

private lemma resBounds_sound_of_pin {α : Assignment resNet} (haff : AffineHolds resNet α)
    (hpin : -1 ≤ inputOf resNet α ⟨0, by decide⟩ ∧ inputOf resNet α ⟨0, by decide⟩ ≤ 1)
    (r : resNet.ReluNeuron) :
    resBounds.lower r ≤ preVal resNet α r.1 r.2.not_isInput ∧
      preVal resNet α r.1 r.2.not_isInput ≤ resBounds.upper r := by
  obtain ⟨h1, h2, _⟩ := resQuery_affine_eq haff
  rcases resNet_relu_cases r with rfl | rfl
  · change resBounds.lower resNeuron1 ≤ preVal resNet α 1 (by decide) ∧
      preVal resNet α 1 (by decide) ≤ resBounds.upper resNeuron1
    rw [h1]
    simpa [resBounds, resNeuron1] using hpin
  · change resBounds.lower resNeuron2 ≤ preVal resNet α 2 (by decide) ∧
      preVal resNet α 2 (by decide) ≤ resBounds.upper resNeuron2
    rw [h2]
    simp only [resBounds, resNeuron2]
    constructor <;> norm_num <;> linarith [hpin.1, hpin.2]

lemma resBounds_sound_sat : SoundBounds resQuerySat resBounds := fun _ hα r ↦
  resBounds_sound_of_pin hα.1 hα.2.2.1 r

lemma resBounds_sound_unsat : SoundBounds resQueryUnsat resBounds := fun _ hα r ↦
  resBounds_sound_of_pin hα.1 hα.2.2.1 r

/-- Explicit variable assignment on `resNet` determined by input `x0` and hidden post-activations
`a1, a2`. -/
noncomputable def resAssignOfValues (x0 a1 a2 : ℝ) : Assignment resNet
  | .post 0 _ => x0
  | .post 1 _ => a1
  | .post 2 _ => a2
  | .post 3 hn => absurd rfl hn
  | .pre 0 hn => absurd rfl hn
  | .pre 1 _ => x0
  | .pre 2 _ => x0 - 1 / 2
  | .pre 3 _ => a1 - 2 * a2

private lemma resAssignOfValues_affine (x0 a1 a2 : ℝ) :
    AffineHolds resNet (resAssignOfValues x0 a1 a2) := by
  intro n hn
  rw [preVal_apply]
  have hp0 : postVal resNet (resAssignOfValues x0 a1 a2) 0 = x0 :=
    postVal_of_not_isOutput resNet _ (by decide)
  have hp1 : postVal resNet (resAssignOfValues x0 a1 a2) 1 = a1 :=
    postVal_of_not_isOutput resNet _ (by decide)
  have hp2 : postVal resNet (resAssignOfValues x0 a1 a2) 2 = a2 :=
    postVal_of_not_isOutput resNet _ (by decide)
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl
  · exact absurd rfl hn
  · rw [resNet_sum_1, hp0]; rfl
  · rw [resNet_sum_2, hp0]; rfl
  · rw [resNet_sum_3, hp1, hp2]; rfl

/-- Relaxed assignment at `x = 1/2, 1^a = 3/4, 2^a = 0, y = 3/4`: feasible for the Planet
relaxation on both `resQuerySat` and `resQueryUnsat`, with strictly positive SoI (`1/4`). -/
noncomputable def resRelaxedAssign : Assignment resNet :=
  resAssignOfValues (1 / 2) (3 / 4) 0

/-- Exact counterexample assignment at `x = 1/2, 1^a = 1/2, 2^a = 0, y = 1/2` for `resQuerySat`. -/
noncomputable def resExactSatAssign : Assignment resNet :=
  resAssignOfValues (1 / 2) (1 / 2) 0

theorem resRelaxedAssign_planetSat :
    PlanetModels resQuerySat resBounds resRelaxedAssign ∧
    PlanetModels resQueryUnsat resBounds resRelaxedAssign ∧
    0 < soiFun resNet resRelaxedAssign := by
  have hrel : PlanetReluHolds resNet resBounds resRelaxedAssign := by
    intro r
    rcases resNet_relu_cases r with rfl | rfl
    · have hp : preVal resNet resRelaxedAssign resNeuron1.1 resNeuron1.2.not_isInput = 1 / 2 :=
        rfl
      have ha : postVal resNet resRelaxedAssign resNeuron1.1 = 3 / 4 := rfl
      rw [hp, ha, planetNeuronRel_def]
      simp only [resBounds, resNeuron1, ↓reduceIte, reluTriangle_iff]
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      norm_num
    · have hp : preVal resNet resRelaxedAssign resNeuron2.1 resNeuron2.2.not_isInput = 0 := by
        simp [preVal_apply, resRelaxedAssign, resAssignOfValues, resNeuron2]
      have ha : postVal resNet resRelaxedAssign resNeuron2.1 = 0 := rfl
      rw [hp, ha, planetNeuronRel_def]
      simp only [resBounds, resNeuron2, reluTriangle_iff]
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      norm_num
  have haff := resAssignOfValues_affine (1 / 2) (3 / 4) 0
  have hneg1 : NegPropHolds resQuerySat resRelaxedAssign := by
    rw [negPropHolds_def]
    simp [resQuerySat, inputOf_apply, outputOf_apply, resRelaxedAssign, resAssignOfValues]
    norm_num
  have hneg2 : NegPropHolds resQueryUnsat resRelaxedAssign := by
    rw [negPropHolds_def]
    simp [resQueryUnsat, inputOf_apply, outputOf_apply, resRelaxedAssign, resAssignOfValues]
    norm_num
  have hsoi : 0 < soiFun resNet resRelaxedAssign := by
    have hsum : soiFun resNet resRelaxedAssign =
        reluError resNet resRelaxedAssign resNeuron1 +
          reluError resNet resRelaxedAssign resNeuron2 := by
      rw [soiFun_def]
      have huniv : (Finset.univ : Finset resNet.ReluNeuron) = {resNeuron1, resNeuron2} := by
        ext r
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact resNet_relu_cases r
      have hne : resNeuron1 ≠ resNeuron2 := by simp [resNeuron1, resNeuron2, Subtype.ext_iff]
      rw [huniv, Finset.sum_pair hne]
    rw [hsum]
    have he1 : reluError resNet resRelaxedAssign resNeuron1 = 1 / 4 := by
      rw [reluError_apply, preVal_apply, postVal_of_not_isOutput _ _ (by decide)]
      change min (3 / 4 - 1 / 2) (3 / 4 : ℝ) = 1 / 4
      norm_num
    have he2 : reluError resNet resRelaxedAssign resNeuron2 = 0 := by
      rw [reluError_apply, preVal_apply, postVal_of_not_isOutput _ _ (by decide)]
      change min (0 - (1 / 2 - 1 / 2)) (0 : ℝ) = 0
      norm_num
    rw [he1, he2]
    norm_num
  exact ⟨⟨haff, hrel, hneg1⟩, ⟨haff, hrel, hneg2⟩, hsoi⟩

theorem resExactSatAssign_witness :
    resQuerySat.Models resExactSatAssign ∧
    soiFun resNet resExactSatAssign = 0 ∧
    phaseCostFun resNet (fun _ ↦ .active) resExactSatAssign = 0 ∧
    resQuerySat.IsSat ∧ ¬ resQuerySat.prop.Holds := by
  have haff := resAssignOfValues_affine (1 / 2) (1 / 2) 0
  have hrelu : ReluHolds resNet resExactSatAssign := by
    intro r
    rcases resNet_relu_cases r with rfl | rfl
    · have hpre : preVal resNet resExactSatAssign resNeuron1.1 resNeuron1.2.not_isInput = 1 / 2 :=
        rfl
      have hpost : postVal resNet resExactSatAssign resNeuron1.1 = 1 / 2 := rfl
      rw [hpre, hpost, Real.relu_of_nonneg (by norm_num)]
    · have hpre : preVal resNet resExactSatAssign resNeuron2.1 resNeuron2.2.not_isInput = 0 := by
        simp [preVal_apply, resExactSatAssign, resAssignOfValues, resNeuron2]
      have hpost : postVal resNet resExactSatAssign resNeuron2.1 = 0 := rfl
      rw [hpre, hpost, Real.relu_zero]
  have hneg : NegPropHolds resQuerySat resExactSatAssign := by
    rw [negPropHolds_def]
    simp [resQuerySat, inputOf_apply, outputOf_apply, resExactSatAssign, resAssignOfValues]
    norm_num
  have hm : resQuerySat.Models resExactSatAssign := ⟨haff, hrelu, hneg⟩
  have hsoi := soiFun_eq_zero_of_reluHolds resNet hrelu
  have hpc : phaseCostFun resNet (fun _ ↦ .active) resExactSatAssign = 0 := by
    rw [← soiFun_eq_phaseCostFun_of_matchesPattern resNet (α := resExactSatAssign)]
    · exact hsoi
    · intro r
      rcases resNet_relu_cases r with rfl | rfl
      · simp [preVal_apply, resExactSatAssign, resAssignOfValues, resNeuron1]
      · simp [preVal_apply, resExactSatAssign, resAssignOfValues, resNeuron2]
  exact ⟨hm, hsoi, hpc, ⟨_, hm⟩, (isSat_iff_not_holds resQuerySat).mp ⟨_, hm⟩⟩

private lemma resQueryUnsat_splitActive_planetUnsat :
    PlanetUnsat (branchQuery resQueryUnsat (resBounds.splitActive resNeuron1 resBounds_unfixed_1))
      (resBounds.splitActive resNeuron1 resBounds_unfixed_1) := by
  rintro ⟨α, haff, hrel, hneg⟩
  obtain ⟨h1, h2, h3⟩ := resQuery_affine_eq haff
  have hr1 := hrel resNeuron1
  have hr2 := hrel resNeuron2
  have h1_act : postVal resNet α 1 = preVal resNet α 1 (by decide) := by
    have hr1' : planetNeuronRel 0 1 (preVal resNet α 1 (by decide)) (postVal resNet α 1) := by
      simpa [resBounds, resNeuron1] using hr1
    rw [hr1'.eq_relu_of_nonneg le_rfl, Real.relu_of_nonneg (by linarith [hr1'.1])]
  have h2_ge : 0 ≤ postVal resNet α 2 := hr2.nonneg
  have h2_le : preVal resNet α 2 (by decide) ≤ postVal resNet α 2 := hr2.le_post
  have hpout : ¬ (outputOf resNet α ⟨3, by decide⟩ ≤ 5 / 8) := hneg.2
  linarith

private lemma resQueryUnsat_splitInactive_planetUnsat :
    PlanetUnsat (branchQuery resQueryUnsat (resBounds.splitInactive resNeuron1 resBounds_unfixed_1))
      (resBounds.splitInactive resNeuron1 resBounds_unfixed_1) := by
  rintro ⟨α, haff, hrel, hneg⟩
  obtain ⟨_, _, h3⟩ := resQuery_affine_eq haff
  have hr1 := hrel resNeuron1
  have hr2 := hrel resNeuron2
  have h1_inact : postVal resNet α 1 = 0 := by
    have hr1' : planetNeuronRel (-1) 0 (preVal resNet α 1 (by decide)) (postVal resNet α 1) := by
      simpa [resBounds, resNeuron1] using hr1
    rw [hr1'.eq_relu_of_nonpos le_rfl, Real.relu_of_nonpos hr1'.2.1]
  have h2_ge : 0 ≤ postVal resNet α 2 := hr2.nonneg
  have hpout : ¬ (outputOf resNet α ⟨3, by decide⟩ ≤ 5 / 8) := hneg.2
  linarith

/-- End-to-end complete-search verification on `resQueryUnsat`: even though the root Planet
relaxation is satisfiable (`resRelaxedAssign_planetSat`), branching on `resNeuron1` makes both
subproblems `PlanetUnsat` so `completeSearch` returns `none`, proving `resQueryUnsat.IsUnsat` and
`resQueryUnsat.prop.Holds` (`∀ x ∈ [-1, 1], y(x) ≤ 5/8`). -/
theorem resQueryUnsat_verified_by_completeSearch :
    let nodeCheck : NeuronBounds resNet → DeepSoIOutcome resNet := fun b₁ ↦
      @dite _ (PlanetSat (branchQuery resQueryUnsat b₁) b₁) (Classical.propDecidable _)
        (fun _ ↦ .unknown) (fun _ ↦ .unsat)
    let pick : (b₁ : NeuronBounds resNet) → ℕ →
        (∃ r : resNet.ReluNeuron, b₁.IsUnfixed r) →
          { r : resNet.ReluNeuron // b₁.IsUnfixed r } := fun b₁ _ h ↦
      @dite _ (b₁.IsUnfixed resNeuron1) (Classical.propDecidable _)
        (fun h1 ↦ ⟨resNeuron1, h1⟩)
        (fun _ ↦ ⟨Classical.choose h, Classical.choose_spec h⟩)
    completeSearch resQueryUnsat id (boundsRefines_refl resQueryUnsat) nodeCheck pick resBounds 0 =
        none ∧
      resQueryUnsat.IsUnsat ∧ resQueryUnsat.prop.Holds := by
  intro nodeCheck pick
  have hroot_sat : PlanetSat (branchQuery resQueryUnsat resBounds) resBounds := by
    refine ⟨resRelaxedAssign, resRelaxedAssign_planetSat.2.1.1,
      resRelaxedAssign_planetSat.2.1.2.1, ?_, resRelaxedAssign_planetSat.2.1.2.2.2⟩
    refine ⟨resRelaxedAssign_planetSat.2.1.2.2.1, fun r ↦ ?_⟩
    have hpre : resNet.evalPre (inputOf resNet resRelaxedAssign) r.1 =
        preVal resNet resRelaxedAssign r.1 r.2.not_isInput := by
      rcases resNet_relu_cases r with rfl | rfl
      · change resNet.evalPre (inputOf resNet resRelaxedAssign) 1 =
          preVal resNet resRelaxedAssign 1 (by decide)
        rw [resNet_evalPre_1, inputOf_apply]
        rfl
      · change resNet.evalPre (inputOf resNet resRelaxedAssign) 2 =
          preVal resNet resRelaxedAssign 2 (by decide)
        rw [resNet_evalPre_2, inputOf_apply]
        simp [preVal_apply, resRelaxedAssign, resAssignOfValues]
    rw [hpre]
    have hrel_r := (planetNeuronRel_def _ _ _ _).mp (resRelaxedAssign_planetSat.2.1.2.1 r)
    exact ⟨hrel_r.1, hrel_r.2.1⟩
  have hcomp_sound := completeSearch_sound_and_complete id (boundsRefines_refl resQueryUnsat)
    nodeCheck
    (fun _ _ h ↦ by dsimp [nodeCheck] at h; split_ifs at h)
    (fun b₁ h ↦ by
      dsimp [nodeCheck] at h
      split_ifs at h with hps
      exact (planetRelaxation_sound_unsat (soundBounds_branchQuery resQueryUnsat b₁) hps).1)
    pick resBounds 0
  have hnone : completeSearch resQueryUnsat id (boundsRefines_refl resQueryUnsat)
      nodeCheck pick resBounds 0 = none := by
    rw [completeSearch_eq]
    dsimp only [id]
    have hnc_root : nodeCheck resBounds = .unknown := dite_eq_left hroot_sat
    rw [hnc_root]
    dsimp only
    have h_unfix : ∃ r : resNet.ReluNeuron, resBounds.IsUnfixed r :=
      ⟨resNeuron1, resBounds_unfixed_1⟩
    rw [dite_eq_left h_unfix]
    have hA_unsat : completeSearch resQueryUnsat id (boundsRefines_refl resQueryUnsat)
        nodeCheck pick (resBounds.splitActive resNeuron1 resBounds_unfixed_1) 1 = none := by
      rw [completeSearch_eq]
      dsimp only [id]
      have hnc : nodeCheck (resBounds.splitActive resNeuron1 resBounds_unfixed_1) = .unsat :=
        dite_eq_right resQueryUnsat_splitActive_planetUnsat
      simp [hnc]
    have hI_unsat : completeSearch resQueryUnsat id (boundsRefines_refl resQueryUnsat)
        nodeCheck pick (resBounds.splitInactive resNeuron1 resBounds_unfixed_1) 1 = none := by
      rw [completeSearch_eq]
      dsimp only [id]
      have hnc : nodeCheck (resBounds.splitInactive resNeuron1 resBounds_unfixed_1) = .unsat :=
        dite_eq_right resQueryUnsat_splitInactive_planetUnsat
      simp [hnc]
    have hpick_eq : pick resBounds 0 h_unfix = ⟨resNeuron1, resBounds_unfixed_1⟩ := by
      dsimp only [pick]
      exact dite_eq_left resBounds_unfixed_1
    simp only [hpick_eq, hA_unsat, hI_unsat]
  have hunsat : resQueryUnsat.IsUnsat := by
    intro hsat
    exact hcomp_sound.2.1 hnone
      ((branchQuery_isSat_iff_of_soundBounds resBounds_sound_unsat).mpr hsat)
  exact ⟨hnone, hunsat, (isUnsat_iff_holds resQueryUnsat).mp hunsat⟩

/-- Closed-negation UNSAT LP verification query on `resNet`: input `x ∈ [-1, 1]`, property
`y < 5/8` (whose negation is the closed half-space `5/8 ≤ y`, making every branch Planet feasible
set a compact polytope). -/
noncomputable def resQueryClosedUnsat : VerificationQuery resNet where
  prop :=
    { pin := fun x ↦ -1 ≤ x ⟨0, by decide⟩ ∧ x ⟨0, by decide⟩ ≤ 1
      pout := fun y ↦ y ⟨3, by decide⟩ < 5 / 8 }

lemma resBounds_sound_closedUnsat : SoundBounds resQueryClosedUnsat resBounds := fun _ hα r ↦
  resBounds_sound_of_pin hα.1 hα.2.2.1 r

private lemma planetNeuronRel_le_max_zero {l u b a : ℝ} (h : planetNeuronRel l u b a) :
    a ≤ max 0 u := by
  rcases h with ⟨hlb, hbu, hif⟩
  split_ifs at hif with hl hu
  · exact hif ▸ hbu.trans (le_max_right 0 u)
  · exact hif ▸ le_max_left 0 u
  · have hdiff : 0 < u - l := by linarith [lt_of_not_ge hl, lt_of_not_ge hu]
    have h1 : a ≤ u / (u - l) * b - u * l / (u - l) := hif.2.2
    have h2 : u / (u - l) * b - u * l / (u - l) = u * (b - l) / (u - l) := by
      field_simp [hdiff.ne']
    have h3 : u * (b - l) / (u - l) ≤ u * (u - l) / (u - l) := by
      have hu_pos : 0 < u := lt_of_not_ge hu
      gcongr
    have h4 : u * (u - l) / (u - l) = u := mul_div_cancel_right₀ u hdiff.ne'
    exact (by linarith : a ≤ u).trans (le_max_right 0 u)

private lemma isClosed_planetNeuronRel_set (l u : ℝ) {f g : Assignment resNet → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    IsClosed {α : Assignment resNet | planetNeuronRel l u (f α) (g α)} := by
  have h1 : IsClosed {α : Assignment resNet | l ≤ f α} := isClosed_le continuous_const hf
  have h2 : IsClosed {α : Assignment resNet | f α ≤ u} := isClosed_le hf continuous_const
  have h3 : IsClosed {α : Assignment resNet |
      if 0 ≤ l then g α = f α else if u ≤ 0 then g α = 0 else reluTriangle l u (f α) (g α)} := by
    split_ifs with hl hu
    · exact isClosed_eq hg hf
    · exact isClosed_eq hg continuous_const
    · have ha : IsClosed {α : Assignment resNet | 0 ≤ g α} := isClosed_le continuous_const hg
      have hb : IsClosed {α : Assignment resNet | f α ≤ g α} := isClosed_le hf hg
      have hc : IsClosed {α : Assignment resNet |
          g α ≤ u / (u - l) * f α - u * l / (u - l)} :=
        isClosed_le hg ((continuous_const.mul hf).sub continuous_const)
      exact ha.inter (hb.inter hc)
  exact h1.inter (h2.inter h3)

/-- Every branch Planet feasible set of `resQueryClosedUnsat` is compact, enabling `compactOptSat`
to discharge the `optSat` optimality contract across the entire search tree. -/
theorem isCompact_planetModels_resQueryClosedUnsat (b₁ : NeuronBounds resNet) :
    IsCompact {α : Assignment resNet | PlanetModels (branchQuery resQueryClosedUnsat b₁) b₁ α} := by
  let U1 : ℝ := max 0 (b₁.upper resNeuron1)
  let U2 : ℝ := max 0 (b₁.upper resNeuron2)
  let boxLo : NetVar resNet → ℝ
    | .post 0 _ => -1 | .post 1 _ => 0 | .post 2 _ => 0 | .post 3 _ => 0
    | .pre 0 _ => 0 | .pre 1 _ => -1 | .pre 2 _ => -(3 / 2) | .pre 3 _ => -(2 * U2)
  let boxHi : NetVar resNet → ℝ
    | .post 0 _ => 1 | .post 1 _ => U1 | .post 2 _ => U2 | .post 3 _ => 0
    | .pre 0 _ => 0 | .pre 1 _ => 1 | .pre 2 _ => 1 / 2 | .pre 3 _ => U1
  have hbox : IsCompact {α : Assignment resNet | ∀ v, α v ∈ Set.Icc (boxLo v) (boxHi v)} :=
    isCompact_pi_infinite fun _ ↦ isCompact_Icc
  have hx : Continuous fun α : Assignment resNet ↦ inputOf resNet α ⟨0, by decide⟩ :=
    continuous_apply _
  have hy : Continuous fun α : Assignment resNet ↦ outputOf resNet α ⟨3, by decide⟩ :=
    continuous_apply _
  have haff : IsClosed {α : Assignment resNet | AffineHolds resNet α} := by
    have heq : {α : Assignment resNet | AffineHolds resNet α} =
        {α : Assignment resNet |
          preVal resNet α 1 (by decide) = inputOf resNet α ⟨0, by decide⟩} ∩
        ({α : Assignment resNet |
          preVal resNet α 2 (by decide) = inputOf resNet α ⟨0, by decide⟩ - 1 / 2} ∩
        {α : Assignment resNet |
          outputOf resNet α ⟨3, by decide⟩ = postVal resNet α 1 - 2 * postVal resNet α 2}) := by
      ext α
      refine ⟨fun h ↦ resQuery_affine_eq h, fun ⟨h1, h2, h3⟩ n hn ↦ ?_⟩
      have hp0 : postVal resNet α 0 = inputOf resNet α ⟨0, by decide⟩ :=
        postVal_of_not_isOutput resNet α (by decide)
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl
      · exact absurd rfl hn
      · rw [resNet_sum_1, hp0]; exact h1
      · rw [resNet_sum_2, hp0]; exact h2
      · rw [resNet_sum_3]; exact h3
    rw [heq]
    have h1 := isClosed_eq (continuous_preVal resNet 1 (by decide)) hx
    have h2 := isClosed_eq (continuous_preVal resNet 2 (by decide))
      (show Continuous fun α ↦ inputOf resNet α ⟨0, by decide⟩ - (1 / 2 : ℝ) from
        hx.sub continuous_const)
    have h3 := isClosed_eq hy (show Continuous fun α ↦
      postVal resNet α 1 - 2 * postVal resNet α 2 from
        (continuous_postVal resNet 1).sub (continuous_const.mul (continuous_postVal resNet 2)))
    exact h1.inter (h2.inter h3)
  have hrel : IsClosed {α : Assignment resNet | PlanetReluHolds resNet b₁ α} := by
    have heq : {α : Assignment resNet | PlanetReluHolds resNet b₁ α} =
        ⋂ r : resNet.ReluNeuron, {α : Assignment resNet |
          planetNeuronRel (b₁.lower r) (b₁.upper r)
            (preVal resNet α r.1 r.2.not_isInput) (postVal resNet α r.1)} := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, planetReluHolds_def]
    rw [heq]
    exact isClosed_iInter fun r ↦ isClosed_planetNeuronRel_set (b₁.lower r) (b₁.upper r)
      (continuous_preVal resNet r.1 r.2.not_isInput) (continuous_postVal resNet r.1)
  have hneg : IsClosed {α : Assignment resNet |
      NegPropHolds (branchQuery resQueryClosedUnsat b₁) α} := by
    have hpin0 : IsClosed {α : Assignment resNet |
        -1 ≤ inputOf resNet α ⟨0, by decide⟩ ∧ inputOf resNet α ⟨0, by decide⟩ ≤ 1} :=
      (isClosed_le continuous_const hx).inter (isClosed_le hx continuous_const)
    have hpinB : IsClosed {α : Assignment resNet | ∀ r : resNet.ReluNeuron,
        b₁.lower r ≤ resNet.evalPre (inputOf resNet α) r.1 ∧
          resNet.evalPre (inputOf resNet α) r.1 ≤ b₁.upper r} := by
      have heq : {α : Assignment resNet | ∀ r : resNet.ReluNeuron,
          b₁.lower r ≤ resNet.evalPre (inputOf resNet α) r.1 ∧
            resNet.evalPre (inputOf resNet α) r.1 ≤ b₁.upper r} =
          ⋂ r : resNet.ReluNeuron, {α : Assignment resNet |
            b₁.lower r ≤ resNet.evalPre (inputOf resNet α) r.1 ∧
              resNet.evalPre (inputOf resNet α) r.1 ≤ b₁.upper r} := by
        ext α; simp
      rw [heq]
      refine isClosed_iInter fun r ↦ ?_
      have hcont : Continuous fun α : Assignment resNet ↦
          resNet.evalPre (inputOf resNet α) r.1 := by
        rcases resNet_relu_cases r with rfl | rfl
        · simpa only [resNeuron1, resNet_evalPre_1] using hx
        · simp only [resNeuron2, resNet_evalPre_2]
          exact hx.sub continuous_const
      exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
    have hpout : IsClosed {α : Assignment resNet | ¬ outputOf resNet α ⟨3, by decide⟩ < 5 / 8} := by
      simpa only [not_lt] using isClosed_le continuous_const hy
    exact (hpin0.inter hpinB).inter hpout
  refine hbox.of_isClosed_subset (haff.inter (hrel.inter hneg)) fun α ⟨haff, hrel, hneg⟩ v ↦ ?_
  obtain ⟨h1, h2, h3⟩ := resQuery_affine_eq haff
  have hx' := hneg.1.1
  have hr1 := hrel resNeuron1
  have hr2 := hrel resNeuron2
  have ha1_lo : 0 ≤ postVal resNet α 1 := hr1.nonneg
  have ha1_hi : postVal resNet α 1 ≤ U1 := planetNeuronRel_le_max_zero hr1
  have ha2_lo : 0 ≤ postVal resNet α 2 := hr2.nonneg
  have ha2_hi : postVal resNet α 2 ≤ U2 := planetNeuronRel_le_max_zero hr2
  cases v with
  | post n hn =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl
    · exact hx'
    · exact ⟨ha1_lo, ha1_hi⟩
    · exact ⟨ha2_lo, ha2_hi⟩
    · exact absurd rfl hn
  | pre n hn =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl
    · exact absurd rfl hn
    · change -1 ≤ preVal resNet α 1 (by decide) ∧ preVal resNet α 1 (by decide) ≤ 1
      rw [h1]; exact hx'
    · change -(3 / 2) ≤ preVal resNet α 2 (by decide) ∧ preVal resNet α 2 (by decide) ≤ 1 / 2
      rw [h2]; constructor <;> linarith [hx'.1, hx'.2]
    · change -(2 * U2) ≤ outputOf resNet α ⟨3, by decide⟩ ∧
        outputOf resNet α ⟨3, by decide⟩ ≤ U1
      rw [h3]; constructor <;> linarith

/-- Joint intended-domain instantiation of `completeSearchWithDeepSoI_iff_isSat`, `deepSoISolve`,
`compactOptSat_spec`, `pseudoImpactRun`, and `selectBranchRelu` on `resNet`: the pseudo-impact
heuristic selects `resNeuron1`, `compactOptSat` discharges the optimality contract across every
branch polytope, and `completeSearchWithDeepSoI` returns `none`, proving
`resQueryClosedUnsat.IsUnsat ∧ resQueryClosedUnsat.prop.Holds`. -/
theorem resQueryClosedUnsat_verified_by_completeSearchWithDeepSoI :
    let scores : resNet.ReluNeuron → ℝ :=
      pseudoImpactRun resNet (1 / 2) (initPseudoImpact resNet) [(resNeuron1, 1 / 4, 0)]
    let optSat : (b₁ : NeuronBounds resNet) → ActivationPattern resNet → Assignment resNet × ℝ :=
      fun b₁ ↦ compactOptSat resNet (branchQuery resQueryClosedUnsat b₁) b₁
        (isCompact_planetModels_resQueryClosedUnsat b₁)
    let branchPick : (b₁ : NeuronBounds resNet) → ℕ →
        (∃ r : resNet.ReluNeuron, b₁.IsUnfixed r) →
          { r : resNet.ReluNeuron // b₁.IsUnfixed r } :=
      fun b₁ depth h ↦ selectBranchRelu resNet b₁ scores
        (fun _ h' ↦ ⟨Classical.choose h', Classical.choose_spec h'⟩) depth 0 h
    branchPick resBounds 0 ⟨resNeuron1, resBounds_unfixed_1⟩ =
        ⟨resNeuron1, resBounds_unfixed_1⟩ ∧
      completeSearchWithDeepSoI resQueryClosedUnsat id
          (boundsRefines_refl resQueryClosedUnsat) 0 optSat [] branchPick resBounds 0 = none ∧
      resQueryClosedUnsat.IsUnsat ∧ resQueryClosedUnsat.prop.Holds := by
  intro scores optSat branchPick
  have hpick : branchPick resBounds 0 ⟨resNeuron1, resBounds_unfixed_1⟩ =
      ⟨resNeuron1, resBounds_unfixed_1⟩ := by
    have hmax := selectPseudoImpactRelu_spec resNet resBounds scores
      ⟨resNeuron1, resBounds_unfixed_1⟩ resNeuron1 resBounds_unfixed_1
    have hsc1 : scores resNeuron1 = 1 / 8 := by
      change pseudoImpactRun resNet (1 / 2) (initPseudoImpact resNet)
        [(resNeuron1, 1 / 4, 0)] resNeuron1 = 1 / 8
      rw [pseudoImpactRun_cons, pseudoImpactRun_nil, pseudoImpactStep_apply, Function.update_self,
        initPseudoImpact_apply, emaUpdate_def]
      norm_num
    have hsc2 : scores resNeuron2 = 0 := by
      have hne : resNeuron2 ≠ resNeuron1 := by simp [resNeuron1, resNeuron2, Subtype.ext_iff]
      change pseudoImpactRun resNet (1 / 2) (initPseudoImpact resNet)
        [(resNeuron1, 1 / 4, 0)] resNeuron2 = 0
      rw [pseudoImpactRun_cons, pseudoImpactRun_nil, pseudoImpactStep_apply,
        Function.update_of_ne hne, initPseudoImpact_apply]
    dsimp only [branchPick]
    rw [selectBranchRelu_of_le resNet resBounds scores _ le_rfl]
    apply Subtype.ext
    rcases resNet_relu_cases
        (selectPseudoImpactRelu resNet resBounds scores ⟨resNeuron1, resBounds_unfixed_1⟩).1 with
      h1 | h2
    · exact h1
    · rw [h2, hsc1, hsc2] at hmax; norm_num at hmax
  have hunsat : resQueryClosedUnsat.IsUnsat := by
    intro hsat
    have hsat_branch := (branchQuery_isSat_iff_of_soundBounds resBounds_sound_closedUnsat).mpr hsat
    rw [branchQuery_isSat_iff_split resQueryClosedUnsat resBounds resNeuron1
      resBounds_unfixed_1] at hsat_branch
    rcases hsat_branch with hA | hI
    · refine (planetRelaxation_sound_unsat
        (soundBounds_branchQuery resQueryClosedUnsat _) ?_).1 hA
      rintro ⟨α, haff, hrel, hneg⟩
      obtain ⟨h1, h2, h3⟩ := resQuery_affine_eq haff
      have hr1 : planetNeuronRel 0 1 (preVal resNet α 1 (by decide)) (postVal resNet α 1) := by
        simpa [resBounds, resNeuron1] using hrel resNeuron1
      have h1_act : postVal resNet α 1 = preVal resNet α 1 (by decide) := by
        rw [hr1.eq_relu_of_nonneg le_rfl, Real.relu_of_nonneg (by linarith [hr1.1])]
      have h2_ge : 0 ≤ postVal resNet α 2 := (hrel resNeuron2).nonneg
      have h2_le : preVal resNet α 2 (by decide) ≤ postVal resNet α 2 := (hrel resNeuron2).le_post
      have hpout : ¬ (outputOf resNet α ⟨3, by decide⟩ < 5 / 8) := hneg.2
      linarith
    · refine (planetRelaxation_sound_unsat
        (soundBounds_branchQuery resQueryClosedUnsat _) ?_).1 hI
      rintro ⟨α, haff, hrel, hneg⟩
      obtain ⟨_, _, h3⟩ := resQuery_affine_eq haff
      have hr1 : planetNeuronRel (-1) 0 (preVal resNet α 1 (by decide)) (postVal resNet α 1) := by
        simpa [resBounds, resNeuron1] using hrel resNeuron1
      have h1_inact : postVal resNet α 1 = 0 := by
        rw [hr1.eq_relu_of_nonpos le_rfl, Real.relu_of_nonpos hr1.2.1]
      have h2_ge : 0 ≤ postVal resNet α 2 := (hrel resNeuron2).nonneg
      have hpout : ¬ (outputOf resNet α ⟨3, by decide⟩ < 5 / 8) := hneg.2
      linarith
  have hend := completeSearchWithDeepSoI_iff_isSat resBounds_sound_closedUnsat
    id (boundsRefines_refl resQueryClosedUnsat) 0 optSat
    (fun b₁ hsat π ↦
      compactOptSat_spec resNet (isCompact_planetModels_resQueryClosedUnsat b₁) hsat π)
    [] (fun _ hp ↦ absurd hp (List.not_mem_nil)) branchPick
  have hnone : completeSearchWithDeepSoI resQueryClosedUnsat id
      (boundsRefines_refl resQueryClosedUnsat) 0 optSat [] branchPick resBounds 0 = none :=
    Option.not_isSome_iff_eq_none.mp (fun hs ↦ hunsat (hend.2.2.mp hs))
  exact ⟨hpick, hnone, hunsat, (isUnsat_iff_holds resQueryClosedUnsat).mp hunsat⟩

end ResidualExamples

/-! ### 2. Negative Boundary Witness for `reluTriangle` on Fixed Intervals -/

/-- The raw Planet triangle upper bound `reluTriangle l u b (Real.relu b)` fails when `0 < l < u`
(here `l = 1`, `u = 2`, `b = 1`), demonstrating why `planetNeuronRel` must enforce the exact ReLU
equations `a = b` (`0 ≤ l`) and `a = 0` (`u ≤ 0`) piecewise on fixed intervals. -/
theorem not_reluTriangle_of_pos_interval : ¬ reluTriangle 1 2 1 (Real.relu 1) := by
  intro ⟨_, _, hupper⟩
  rw [Real.relu_of_nonneg zero_le_one] at hupper
  norm_num at hupper

end Papers.arxiv_2203_11201
