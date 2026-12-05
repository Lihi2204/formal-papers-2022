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

public import Papers.arxiv_2203_11201.CompleteSearch
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

/-!
# Bridge from `TauCeti.Neuromanifold.MLPSpec` to `ReluNetwork`

Provides the canonical embedding `ReluNetwork.ofMLPSpec` from `TauCeti.Neuromanifold.MLPSpec ℝ L`
(`TauCeti.Geometry.Neuromanifold.MLP.Basic`) into `ReluNetwork`, proves exact layer-by-layer and
output-layer semantic equivalence (`evalPost_ofMLPSpec`, `evalOutput_ofMLPSpec`), and gives a
non-vacuous depth-2 `MLPSpec` instantiation of Theorem 1 (`soi_satisfies_condition_one`) and the
Appendix C convergence theorem (`tendsto_prob_ever_samples_pattern_one`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_11201

open scoped BigOperators
open MeasureTheory ProbabilityTheory TauCeti.Neuromanifold TauCeti.Probability VerificationQuery

/-! ### Bridge from `TauCeti.Neuromanifold.MLPSpec` to `ReluNetwork` -/

section MLPSpecBridge

/-- Neuron index type for embedding a `TauCeti.Neuromanifold.MLPSpec` of depth `L` into
`ReluNetwork`: pairs of `(layer i, coordinate k : Fin (A.width i))`. -/
abbrev MLPSpecNeuron {L : ℕ} (A : MLPSpec ℝ L) : Type :=
  Σ i : Fin (L + 1), Fin (A.width i)

/-- Weight matrix entries extracted from `θ : A.Parameters` between adjacent layers of `A`. -/
def mlpWeight {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (p q : MLPSpecNeuron A) : ℝ :=
  if hp : p.1.val = 0 then 0
  else
    let idx : Fin L := ⟨p.1.val - 1, by omega⟩
    have hp_eq : p.1 = idx.succ := Fin.ext (by dsimp [idx]; omega)
    if hq : q.1 = idx.castSucc then
      (θ idx).1 (Fin.cast (congrArg A.width hp_eq) p.2) (Fin.cast (congrArg A.width hq) q.2)
    else 0

/-- Bias vector entries extracted from `θ : A.Parameters` for non-input layers of `A`. -/
def mlpBias {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (p : MLPSpecNeuron A) : ℝ :=
  if hp : p.1.val = 0 then 0
  else
    let idx : Fin L := ⟨p.1.val - 1, by omega⟩
    have hp_eq : p.1 = idx.succ := Fin.ext (by dsimp [idx]; omega)
    (θ idx).2 (Fin.cast (congrArg A.width hp_eq) p.2)

private lemma mlpBias_succ {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (i : Fin L) (k : Fin (A.width i.succ)) :
    mlpBias A θ ⟨i.succ, k⟩ = (θ i).2 k := by
  simp [mlpBias]

private lemma mlpWeight_succ_castSucc {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (i : Fin L) (k : Fin (A.width i.succ)) (m : Fin (A.width i.castSucc)) :
    mlpWeight A θ ⟨i.succ, k⟩ ⟨i.castSucc, m⟩ = (θ i).1 k m := by
  simp [mlpWeight]

private lemma mlpWeight_succ_of_ne {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (i : Fin L) (k : Fin (A.width i.succ)) {j : Fin (L + 1)} (hj : j ≠ i.castSucc)
    (m : Fin (A.width j)) :
    mlpWeight A θ ⟨i.succ, k⟩ ⟨j, m⟩ = 0 := by
  dsimp [mlpWeight]
  exact dite_eq_right hj

/-- Canonical embedding of a positive-depth `TauCeti.Neuromanifold.MLPSpec` with parameter vector
`θ : A.Parameters` as a `ReluNetwork (MLPSpecNeuron A)`. -/
def ReluNetwork.ofMLPSpec {L : ℕ} (A : MLPSpec ℝ L) (hL : 0 < L) (θ : A.Parameters) :
    ReluNetwork (MLPSpecNeuron A) where
  depth := L
  depthPos := hL
  layer p := p.1
  weight := mlpWeight A θ
  bias := mlpBias A θ

/-- Input-layer coordinates extracted for `A.evalPrefix` from an input assignment on
`ReluNetwork.ofMLPSpec A hL θ`. -/
def mlpInputOf {L : ℕ} (A : MLPSpec ℝ L) (hL : 0 < L) (θ : A.Parameters)
    (x : (ReluNetwork.ofMLPSpec A hL θ).InputNeuron → ℝ) : Fin (A.width 0) → ℝ :=
  fun k ↦ x ⟨⟨0, k⟩, rfl⟩

/-- Exact forward-evaluation correspondence: on any ReLU `MLPSpec` (`A.activation j = Real.relu`),
`evalPost` on `ReluNetwork.ofMLPSpec` agrees layer-by-layer with `MLPSpec.evalPrefix`. -/
theorem evalPost_ofMLPSpec {L : ℕ} (A : MLPSpec ℝ L) (hL : 0 < L) (θ : A.Parameters)
    (hact : ∀ j : Fin (L - 1), A.activation j = Real.relu)
    (x : (ReluNetwork.ofMLPSpec A hL θ).InputNeuron → ℝ)
    (i : Fin (L + 1)) (k : Fin (A.width i)) :
    (ReluNetwork.ofMLPSpec A hL θ).evalPost x ⟨i, k⟩ =
      A.evalPrefix θ (mlpInputOf A hL θ x) i k := by
  induction i using Fin.induction with
  | zero =>
    have h0 : (ReluNetwork.ofMLPSpec A hL θ).IsInputNeuron ⟨0, k⟩ := rfl
    rw [ReluNetwork.evalPost_of_isInput _ x h0, MLPSpec.evalPrefix_zero]
    rfl
  | succ i ih =>
    have hnot0 : ¬ (ReluNetwork.ofMLPSpec A hL θ).IsInputNeuron ⟨i.succ, k⟩ := by
      rw [ReluNetwork.isInputNeuron_iff]
      exact Fin.succ_ne_zero i
    have hpre : (ReluNetwork.ofMLPSpec A hL θ).evalPre x ⟨i.succ, k⟩ =
        (θ i).1.mulVec (A.evalPrefix θ (mlpInputOf A hL θ x) i.castSucc) k + (θ i).2 k := by
      rw [ReluNetwork.evalPre_def]
      change mlpBias A θ ⟨i.succ, k⟩ +
          ∑ j : MLPSpecNeuron A,
            (if j.1 < i.succ then
              mlpWeight A θ ⟨i.succ, k⟩ j *
                (ReluNetwork.ofMLPSpec A hL θ).evalPost x j
            else 0) = _
      rw [mlpBias_succ, Fintype.sum_sigma]
      rw [Finset.sum_eq_single i.castSucc]
      · simp only [Fin.castSucc_lt_succ, ↓reduceIte]
        rw [add_comm, Matrix.mulVec, dotProduct]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mlpWeight_succ_castSucc, ih m]
      · intro j _ hjne
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        split_ifs with hlt
        · rw [mlpWeight_succ_of_ne A θ i k hjne m, zero_mul]
        · rfl
      · intro hi
        exact absurd (Finset.mem_univ i.castSucc) hi
    by_cases hlast : i.val + 1 = L
    · have ho : (ReluNetwork.ofMLPSpec A hL θ).IsOutputNeuron ⟨i.succ, k⟩ := by
        rw [ReluNetwork.isOutputNeuron_iff]
        exact Fin.ext hlast
      rw [ReluNetwork.evalPost_of_isOutput _ _ ho, hpre,
        MLPSpec.evalPrefix_succ_of_val_add_one_eq A θ _ i hlast, Pi.add_apply]
    · have hlt : i.val + 1 < L := lt_of_le_of_ne (Nat.succ_le_of_lt i.isLt) hlast
      have hno : ¬ (ReluNetwork.ofMLPSpec A hL θ).IsOutputNeuron ⟨i.succ, k⟩ := by
        rw [ReluNetwork.isOutputNeuron_iff, Fin.ext_iff]
        exact hlast
      have hr : (ReluNetwork.ofMLPSpec A hL θ).IsReluNeuron ⟨i.succ, k⟩ := ⟨hnot0, hno⟩
      rw [ReluNetwork.evalPost_of_isRelu _ _ hr, hpre, MLPSpec.evalPrefix_succ,
        A.layerActivation_of_lt i hlt, hact ⟨i.val, by omega⟩]

/-- Exact output-layer agreement between `ReluNetwork.ofMLPSpec` and `MLPSpec.realize`. -/
theorem evalOutput_ofMLPSpec {L : ℕ} (A : MLPSpec ℝ L) (hL : 0 < L) (θ : A.Parameters)
    (hact : ∀ j : Fin (L - 1), A.activation j = Real.relu)
    (x : (ReluNetwork.ofMLPSpec A hL θ).InputNeuron → ℝ) (k : Fin (A.width (Fin.last L))) :
    (ReluNetwork.ofMLPSpec A hL θ).evalOutput x ⟨⟨Fin.last L, k⟩, rfl⟩ =
      A.realize θ (mlpInputOf A hL θ x) k := by
  rw [ReluNetwork.evalOutput_apply, MLPSpec.realize_def]
  exact evalPost_ofMLPSpec A hL θ hact x (Fin.last L) k

/-- Explicit depth-2 `MLPSpec` (`1 → 1 → 1`, ReLU hidden layer) matching
`TauCeti.Neuromanifold.reluActivation` on its hidden layer. -/
@[reducible] def twoLayerMLPSpec : MLPSpec ℝ 2 where
  width _ := 1
  activation _ := Real.relu

/-- Parameters `W₁ = [[1]]`, `b₁ = [0]`, `W₂ = [[1]]`, `b₂ = [0]` for `twoLayerMLPSpec`. -/
noncomputable def twoLayerParams : twoLayerMLPSpec.Parameters :=
  fun _ ↦ (Matrix.of ![![1]], ![0])

/-- Verification query on `twoLayerMLPSpec`: for `x ∈ [0, 1]`, checks whether `y ≤ 1/2`. -/
noncomputable def twoLayerQuery :
    VerificationQuery (ReluNetwork.ofMLPSpec twoLayerMLPSpec (by decide) twoLayerParams) where
  prop :=
    { pin := fun x ↦ 0 ≤ x ⟨⟨0, 0⟩, rfl⟩ ∧ x ⟨⟨0, 0⟩, rfl⟩ ≤ 1
      pout := fun y ↦ y ⟨⟨2, 0⟩, rfl⟩ ≤ 1 / 2 }

/-- Constant zero-one bounds on `twoLayerMLPSpec`. -/
noncomputable def twoLayerBounds :
    NeuronBounds (ReluNetwork.ofMLPSpec twoLayerMLPSpec (by decide) twoLayerParams) where
  lower _ := 0
  upper _ := 1
  lower_le_upper _ := by norm_num

/-- Non-vacuous joint instantiation of `soi_satisfies_condition_one` and
`tendsto_prob_ever_samples_pattern_one` on the `MLPSpec`-embedded network `twoLayerMLPSpec`. -/
theorem twoLayerMLPSpec_theorems :
    SoICondition twoLayerQuery (PlanetModels twoLayerQuery twoLayerBounds)
      (soiFun (ReluNetwork.ofMLPSpec twoLayerMLPSpec (by decide) twoLayerParams)) ∧
    (∀ (ν : Measure (ActivationPattern
        (ReluNetwork.ofMLPSpec twoLayerMLPSpec (by decide) twoLayerParams)))
      [IsProbabilityMeasure ν] (s : ActivationPattern
        (ReluNetwork.ofMLPSpec twoLayerMLPSpec (by decide) twoLayerParams)),
      Filter.Tendsto
        (fun n : ℕ ↦ (markovChainLaw ν (deepSoIMHKernel _ twoLayerQuery twoLayerBounds 10)).real
          {ω | ∃ k ≤ n, ω k = s})
        Filter.atTop (nhds 1)) := by
  have hsound : SoundBounds twoLayerQuery twoLayerBounds := by
    intro α hα r
    rcases r with ⟨⟨i, k⟩, hnr⟩
    have hi : i = 1 := by
      have h0 : i ≠ 0 := fun h ↦ hnr.1 h
      have h2 : i ≠ 2 := fun h ↦ hnr.2 h
      fin_cases i
      · exact absurd rfl h0
      · rfl
      · exact absurd rfl h2
    subst hi
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    have hpin := hα.2.2.1
    have hpre := hα.1 ⟨1, 0⟩ hnr.1
    have heq_in : preVal _ α ⟨1, 0⟩ hnr.1 = inputOf _ α ⟨⟨0, 0⟩, rfl⟩ := by
      rw [hpre, inputOf_apply]
      have hp0 : postVal (ReluNetwork.ofMLPSpec twoLayerMLPSpec (by decide) twoLayerParams)
          α ⟨0, 0⟩ = α (.post ⟨0, 0⟩ (by intro h; cases h)) :=
        postVal_of_not_isOutput _ α (by intro h; cases h)
      have hb : (ReluNetwork.ofMLPSpec twoLayerMLPSpec (by decide) twoLayerParams).bias ⟨1, 0⟩ =
          0 := by
        simp [ReluNetwork.ofMLPSpec, mlpBias, twoLayerParams]
      have hw0 : (ReluNetwork.ofMLPSpec twoLayerMLPSpec (by decide) twoLayerParams).weight
          ⟨1, 0⟩ ⟨0, 0⟩ = 1 := by
        simp [ReluNetwork.ofMLPSpec, mlpWeight, twoLayerParams]
      change _ + ∑ j : MLPSpecNeuron twoLayerMLPSpec, _ = _
      rw [Fintype.sum_sigma, Fin.sum_univ_three, Fin.sum_univ_one, Fin.sum_univ_one,
        Fin.sum_univ_one]
      have hl0 : (ReluNetwork.ofMLPSpec twoLayerMLPSpec (by decide) twoLayerParams).layer ⟨0, 0⟩ <
          (ReluNetwork.ofMLPSpec twoLayerMLPSpec (by decide) twoLayerParams).layer ⟨1, 0⟩ := by
        decide
      have hl1 : ¬ (ReluNetwork.ofMLPSpec twoLayerMLPSpec (by decide) twoLayerParams).layer ⟨1, 0⟩ <
          (ReluNetwork.ofMLPSpec twoLayerMLPSpec (by decide) twoLayerParams).layer ⟨1, 0⟩ := by
        decide
      have hl2 : ¬ (ReluNetwork.ofMLPSpec twoLayerMLPSpec (by decide) twoLayerParams).layer ⟨2, 0⟩ <
          (ReluNetwork.ofMLPSpec twoLayerMLPSpec (by decide) twoLayerParams).layer ⟨1, 0⟩ := by
        decide
      simp only [hb, hw0, hp0, hl0, hl1, hl2, ↓reduceIte, one_mul, zero_add, add_zero]
    rw [heq_in]
    exact hpin
  exact ⟨soi_satisfies_condition_one twoLayerQuery twoLayerBounds hsound,
    fun ν _ s ↦ tendsto_prob_ever_samples_pattern_one _ twoLayerQuery twoLayerBounds 10 ν s⟩

end MLPSpecBridge

end Papers.arxiv_2203_11201
