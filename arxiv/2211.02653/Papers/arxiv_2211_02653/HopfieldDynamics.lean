module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Biesner, Thore Gerlach, Christian
   Bauckhage, Bernd Kliem, Rafet Sifa, "Solving Subset Sum Problems using Quantum Inspired
   Optimization Algorithms with Applications in Auditing and Financial Data Analysis",
   arXiv:2211.02653 (v1), https://arxiv.org/abs/2211.02653. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.HopfieldConvergence
public import Papers.arxiv_2211_02653.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hopfield Network Energy, Euclidean Gradient, and Asynchronous Convergence

Formalization under standard Lean axioms of the Hopfield network dynamics in Section 2.1 of
David Biesner, Thore Gerlach, Christian Bauckhage, Bernd Kliem, and Rafet Sifa, *"Solving Subset
Sum Problems using Quantum Inspired Optimization Algorithms with Applications in Auditing and
Financial Data Analysis"* (`arXiv:2211.02653v1`, `paper_doceng.tex`),
built on `PaperLib.NumericalAnalysis.NeuralNetwork.HopfieldConvergence` and
`Papers.arxiv_2211_02653.Defs`.

## Main declarations

- **Section 2.1 Hopfield dynamical guarantees**: `hopfield_gradient_eq`,
  `hopfield_lyapunov_monotone`, `hopfield_strict_energy_drop`, `hopfield_traj_length_bound`,
  `hopfield_async_convergence`, `hopfield_steepest_convergence`,
  `hopfield_nonGlobal_localMin_exists`.
- **Explicit 6-neuron multi-step energy-descent witness**: `sixNeuronState0`, `sixNeuronState1`,
  `sixNeuronState2`, `sixNeuronNet`, `sixNeuronNet_isWellFormed`, `sixNeuronNet_interactionGraph`,
  `sixNeuronNet_two_step_trajectory`.
- **Explicit 2-neuron non-global local-optimum witness**: `suboptimalFixedPointNet`,
  `suboptimalFixedPointNet_witness`.
-/

public section

namespace Papers.arxiv_2211_02653

open scoped Matrix
open NeuralNetwork Optimization.Qubo

/-! ### Section 2.1 Hopfield network dynamical and convergence guarantees -/

section SectionIIITheorems

/-- **Euclidean Energy Gradient Theorem**: for a symmetric Hopfield network, the `Mathlib` gradient
`gradient net.euclideanEnergy x` equals `WithLp.toLp 2 (-net.localField x.ofLp)`
(`∇E(s) = -W s + θ`). -/
theorem hopfield_gradient_eq {ι : Type*} [Fintype ι]
    {net : HopfieldNet ι} (h : net.IsSymmetric) (x : EuclideanSpace ℝ ι) :
    gradient net.euclideanEnergy x = WithLp.toLp 2 (-net.localField x.ofLp) :=
  net.gradient_euclideanEnergy h x

/-- **Hopfield Lyapunov Monotonicity Theorem**: for a well-formed (`IsSymmetric` and `IsHollow`)
Hopfield network and bipolar state `s ∈ {-1, 1}^ι`, updating a single neuron never increases the
Hopfield energy. -/
theorem hopfield_lyapunov_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (h : net.IsWellFormed)
    {s : ι → ℝ} (hs : IsIsingSpinVec s) (i : ι) :
    net.energy (net.updateNeuron s i) ≤ net.energy s :=
  net.energy_updateNeuron_le h hs i

/-- **Strict Hopfield Energy Decrease**: when neuron `i` changes state under a nonzero local field
on a well-formed Hopfield network, `net.energy` strictly decreases. -/
theorem hopfield_strict_energy_drop {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (h : net.IsWellFormed)
    {s : ι → ℝ} (hs : IsIsingSpinVec s)
    {i : ι} (hne : net.updateNeuron s i ≠ s) (hfield : net.localField s i ≠ 0) :
    net.energy (net.updateNeuron s i) < net.energy s :=
  net.energy_updateNeuron_lt h hs hne hfield

/-- **Strict Asynchronous Trajectory Length Bound**: any sequence of `T` strictly state-changing
single-neuron updates of a well-formed Hopfield network from an initial bipolar state satisfies
`T < 2 ^ Fintype.card ι`. -/
theorem hopfield_traj_length_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed)
    {seq : ℕ → (ι → ℝ)} {T : ℕ}
    (h0 : IsIsingSpinVec (seq 0))
    (hstep : ∀ k < T, ∃ i : ι, seq (k + 1) = net.updateNeuron (seq k) i ∧ seq (k + 1) ≠ seq k) :
    T < 2 ^ Fintype.card ι :=
  net.traj_length_lt_two_pow_card hw h0 hstep

/-- **Finite-Step Asynchronous Convergence Theorem**: for any well-formed Hopfield network and
initial bipolar state `s₀ ∈ {-1, 1}^ι`, `net.convergeFrom s₀` is an asynchronous fixed point, a
one-flip local minimum, and has energy at most `net.energy s₀`. -/
theorem hopfield_async_convergence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed)
    {s₀ : ι → ℝ} (hs₀ : IsIsingSpinVec s₀) :
    net.IsFixedPoint (net.convergeFrom s₀) ∧
      net.IsOneFlipLocalMin (net.convergeFrom s₀) ∧
      net.energy (net.convergeFrom s₀) ≤ net.energy s₀ :=
  ⟨net.isFixedPoint_convergeFrom hw hs₀, net.isOneFlipLocalMin_convergeFrom hw hs₀,
    net.energy_convergeFrom_le hw hs₀⟩

/-- **Finite-Step Steepest-Descent Convergence Theorem**: for any well-formed Hopfield network and
initial bipolar state `s₀ ∈ {-1, 1}^ι`, `net.steepestConvergeFrom s₀` is an asynchronous fixed
point, a one-flip local minimum, and has energy at most `net.energy s₀`. -/
theorem hopfield_steepest_convergence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (hw : net.IsWellFormed)
    {s₀ : ι → ℝ} (hs₀ : IsIsingSpinVec s₀) :
    net.IsFixedPoint (net.steepestConvergeFrom s₀) ∧
      net.IsOneFlipLocalMin (net.steepestConvergeFrom s₀) ∧
      net.energy (net.steepestConvergeFrom s₀) ≤ net.energy s₀ :=
  ⟨net.isFixedPoint_steepestConvergeFrom hw hs₀,
    net.isOneFlipLocalMin_steepestConvergeFrom hw hs₀,
    net.energy_steepestConvergeFrom_le hw hs₀⟩

/-- **Existence of Spurious Non-Global Local Optima**: there exists a well-formed two-neuron
Hopfield network and a bipolar spin state that is a fixed point, a one-flip local minimum, and
invariant under `convergeFrom`, yet fails to be a global minimum. -/
theorem hopfield_nonGlobal_localMin_exists :
    ∃ (net : HopfieldNet (Fin 2)) (s : Fin 2 → ℝ),
      net.IsWellFormed ∧ net.IsFixedPoint s ∧ net.IsOneFlipLocalMin s ∧
        net.convergeFrom s = s ∧ ¬ net.IsGlobalMin s :=
  HopfieldNet.exists_nonGlobal_isOneFlipLocalMin

end SectionIIITheorems

/-! ### Explicit 6-neuron energy-descent trajectory and 2-neuron local-minimum witnesses -/

section Witnesses

/-- Initial 6-neuron bipolar state `![1, -1, -1, 1, -1, 1]` with active (`+1`) neuron set
`{0, 3, 5}`. -/
@[expose] def sixNeuronState0 : Fin 6 → ℝ := ![1, -1, -1, 1, -1, 1]

/-- Definitional unfolding for `sixNeuronState0`. -/
theorem sixNeuronState0_def : sixNeuronState0 = ![(1 : ℝ), -1, -1, 1, -1, 1] := rfl

/-- Coordinatewise evaluation of `sixNeuronState0`. -/
@[simp, grind =]
theorem sixNeuronState0_apply (i : Fin 6) :
    sixNeuronState0 i = (![(1 : ℝ), -1, -1, 1, -1, 1] : Fin 6 → ℝ) i := rfl

/-- Intermediate 6-neuron bipolar state `![1, 1, -1, 1, -1, 1]` with active (`+1`) neuron set
`{0, 1, 3, 5}` after neuron `1` activates. -/
@[expose] def sixNeuronState1 : Fin 6 → ℝ := ![1, 1, -1, 1, -1, 1]

/-- Definitional unfolding for `sixNeuronState1`. -/
theorem sixNeuronState1_def : sixNeuronState1 = ![(1 : ℝ), 1, -1, 1, -1, 1] := rfl

/-- Coordinatewise evaluation of `sixNeuronState1`. -/
@[simp, grind =]
theorem sixNeuronState1_apply (i : Fin 6) :
    sixNeuronState1 i = (![(1 : ℝ), 1, -1, 1, -1, 1] : Fin 6 → ℝ) i := rfl

/-- Converged 6-neuron bipolar state `![1, 1, -1, 1, -1, -1]` with active (`+1`) neuron set
`{0, 1, 3}` after neuron `5` deactivates. -/
@[expose] def sixNeuronState2 : Fin 6 → ℝ := ![1, 1, -1, 1, -1, -1]

/-- Definitional unfolding for `sixNeuronState2`. -/
theorem sixNeuronState2_def : sixNeuronState2 = ![(1 : ℝ), 1, -1, 1, -1, -1] := rfl

/-- Coordinatewise evaluation of `sixNeuronState2`. -/
@[simp, grind =]
theorem sixNeuronState2_apply (i : Fin 6) :
    sixNeuronState2 i = (![(1 : ℝ), 1, -1, 1, -1, -1] : Fin 6 → ℝ) i := rfl

/-- Explicit well-formed 6-neuron Hopfield network storing `sixNeuronState2` with zero thresholds
and complete off-diagonal connectivity `W i j = if i = j then 0 else s₂ i * s₂ j`. -/
@[expose] def sixNeuronNet : HopfieldNet (Fin 6) where
  weights := Matrix.of fun i j ↦
    if i = j then 0 else sixNeuronState2 i * sixNeuronState2 j
  threshold := 0

/-- Definitional unfolding for `sixNeuronNet`. -/
theorem sixNeuronNet_def :
    sixNeuronNet =
      ⟨Matrix.of fun i j ↦ if i = j then 0 else sixNeuronState2 i * sixNeuronState2 j, 0⟩ :=
  rfl

/-- Weight entry formula for `sixNeuronNet`. -/
@[simp, grind =]
theorem sixNeuronNet_weights (i j : Fin 6) :
    sixNeuronNet.weights i j = if i = j then 0 else sixNeuronState2 i * sixNeuronState2 j :=
  rfl

/-- Threshold entry formula for `sixNeuronNet`. -/
@[simp, grind =]
theorem sixNeuronNet_threshold (i : Fin 6) : sixNeuronNet.threshold i = 0 := rfl

/-- `sixNeuronNet` is well-formed (`IsSymmetric` and `IsHollow`). -/
theorem sixNeuronNet_isWellFormed : sixNeuronNet.IsWellFormed := by
  rw [HopfieldNet.isWellFormed_iff, HopfieldNet.isSymmetric_iff, HopfieldNet.isHollow_iff]
  refine ⟨?_, fun i ↦ by simp⟩
  ext i j
  simp only [Matrix.transpose_apply, sixNeuronNet_weights]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h, mul_comm]

/-- `sixNeuronNet` has complete loopless interaction topology
`SimpleGraph.completeGraph (Fin 6)`. -/
theorem sixNeuronNet_interactionGraph :
    sixNeuronNet.interactionGraph = SimpleGraph.completeGraph (Fin 6) := by
  rw [HopfieldNet.interactionGraph_eq_completeGraph_iff]
  intro i j hij
  left
  rw [sixNeuronNet_weights, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- **6-Neuron Multi-Step Strict Energy-Descent Witness**: in `sixNeuronNet`, updating neuron `1`
transitions `sixNeuronState0` (`{0, 3, 5}`, energy `1`) to `sixNeuronState1` (`{0, 1, 3, 5}`,
energy `-5`), and updating neuron `5` transitions `sixNeuronState1` to the fixed-point global
minimum `sixNeuronState2` (`{0, 1, 3}`, energy `-15`), with strict energy descent
`-15 < -5 < 1`. -/
theorem sixNeuronNet_two_step_trajectory :
    IsIsingSpinVec sixNeuronState0 ∧
      sixNeuronNet.updateNeuron sixNeuronState0 1 = sixNeuronState1 ∧
      sixNeuronNet.updateNeuron sixNeuronState1 5 = sixNeuronState2 ∧
      sixNeuronNet.IsFixedPoint sixNeuronState2 ∧
      sixNeuronNet.IsGlobalMin sixNeuronState2 ∧
      sixNeuronNet.energy sixNeuronState0 = 1 ∧
      sixNeuronNet.energy sixNeuronState1 = -5 ∧
      sixNeuronNet.energy sixNeuronState2 = -15 := by
  have hs0 : IsIsingSpinVec sixNeuronState0 := fun i ↦ by
    fin_cases i <;> simp
  have hs2 : IsIsingSpinVec sixNeuronState2 := fun i ↦ by
    fin_cases i <;> simp
  have hstep1 : sixNeuronNet.updateNeuron sixNeuronState0 1 = sixNeuronState1 := by
    ext i
    rw [sixNeuronNet.updateNeuron_apply_eq_ite, sixNeuronNet.localField_eq_sum]
    fin_cases i <;>
      simp only [Fin.sum_univ_six, sixNeuronNet_weights, sixNeuronNet_threshold,
        sixNeuronState0_apply, sixNeuronState1_apply, sixNeuronState2_apply, bipolarSign_apply] <;>
      norm_num
  have hstep2 : sixNeuronNet.updateNeuron sixNeuronState1 5 = sixNeuronState2 := by
    ext i
    rw [sixNeuronNet.updateNeuron_apply_eq_ite, sixNeuronNet.localField_eq_sum]
    fin_cases i <;>
      simp only [Fin.sum_univ_six, sixNeuronNet_weights, sixNeuronNet_threshold,
        sixNeuronState1_apply, sixNeuronState2_apply, bipolarSign_apply] <;>
      norm_num
  have hfp : sixNeuronNet.IsFixedPoint sixNeuronState2 := by
    rw [sixNeuronNet.isFixedPoint_iff_bipolarSign]
    intro i
    rw [sixNeuronNet.localField_eq_sum]
    fin_cases i <;>
      simp only [Fin.sum_univ_six, sixNeuronNet_weights, sixNeuronNet_threshold,
        sixNeuronState2_apply, bipolarSign_apply] <;>
      norm_num
  have he0 : sixNeuronNet.energy sixNeuronState0 = 1 := by
    rw [sixNeuronNet.energy_eq_sum]
    simp only [Fin.sum_univ_six, sixNeuronNet_weights, sixNeuronNet_threshold,
      sixNeuronState0_apply, sixNeuronState2_apply]
    norm_num
  have he1 : sixNeuronNet.energy sixNeuronState1 = -5 := by
    rw [sixNeuronNet.energy_eq_sum]
    simp only [Fin.sum_univ_six, sixNeuronNet_weights, sixNeuronNet_threshold,
      sixNeuronState1_apply, sixNeuronState2_apply]
    norm_num
  have he2 : sixNeuronNet.energy sixNeuronState2 = -15 := by
    rw [sixNeuronNet.energy_eq_sum]
    simp only [Fin.sum_univ_six, sixNeuronNet_weights, sixNeuronNet_threshold,
      sixNeuronState2_apply]
    norm_num
  have hgmin : sixNeuronNet.IsGlobalMin sixNeuronState2 := by
    rw [sixNeuronNet.isGlobalMin_iff]
    refine ⟨hs2, fun s hs ↦ ?_⟩
    rw [he2, sixNeuronNet.energy_eq_sum]
    have hterm : ∀ i j : Fin 6, i ≠ j →
        sixNeuronNet.weights i j * s i * s j ≤ 1 := fun i j hij ↦ by
      rw [sixNeuronNet_weights, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      have h1 : (sixNeuronState2 i * s i) ^ 2 = 1 := by
        rw [mul_pow, hs2.sq_eq_one i, hs.sq_eq_one i, mul_one]
      have h2 : (sixNeuronState2 j * s j) ^ 2 = 1 := by
        rw [mul_pow, hs2.sq_eq_one j, hs.sq_eq_one j, mul_one]
      have hprod :
          (sixNeuronState2 i * sixNeuronState2 j * s i * s j) ^ 2 = 1 := by
        calc
          (sixNeuronState2 i * sixNeuronState2 j * s i * s j) ^ 2
              = (sixNeuronState2 i * s i) ^ 2 * (sixNeuronState2 j * s j) ^ 2 := by ring
          _ = 1 := by rw [h1, h2, mul_one]
      rcases sq_eq_one_iff.mp hprod with hp | hp <;> linarith
    have hsum_le : ∑ i : Fin 6, ∑ j : Fin 6,
        sixNeuronNet.weights i j * s i * s j ≤ 30 := by
      have hrow : ∀ i : Fin 6, ∑ j : Fin 6,
          sixNeuronNet.weights i j * s i * s j ≤ 5 := fun i ↦
        calc
          ∑ j : Fin 6, sixNeuronNet.weights i j * s i * s j
              ≤ ∑ j : Fin 6, if i = j then (0 : ℝ) else 1 := Finset.sum_le_sum fun j _ ↦ by
                split_ifs with hij
                · subst hij; simp
                · exact hterm i j hij
          _ = 5 := by fin_cases i <;> simp [Fin.sum_univ_six] <;> norm_num
      calc
        ∑ i : Fin 6, ∑ j : Fin 6, sixNeuronNet.weights i j * s i * s j
            ≤ ∑ _i : Fin 6, (5 : ℝ) := Finset.sum_le_sum fun i _ ↦ hrow i
        _ = 30 := by norm_num
    have hth : ∑ i : Fin 6, sixNeuronNet.threshold i * s i = 0 := by simp
    linarith
  exact ⟨hs0, hstep1, hstep2, hfp, hgmin, he0, he1, he2⟩

/-- Explicit well-formed 2-neuron Hopfield network exhibiting a strict non-global fixed point. -/
@[expose] noncomputable def suboptimalFixedPointNet : HopfieldNet (Fin 2) where
  weights := !![0, 1; 1, 0]
  threshold := ![0, -(1 / 2 : ℝ)]

/-- Definitional unfolding for `suboptimalFixedPointNet`. -/
theorem suboptimalFixedPointNet_def :
    suboptimalFixedPointNet = ⟨!![0, 1; 1, 0], ![0, -(1 / 2 : ℝ)]⟩ := rfl

/-- Weight entry formula for `suboptimalFixedPointNet`. -/
@[simp, grind =]
theorem suboptimalFixedPointNet_weights (i j : Fin 2) :
    suboptimalFixedPointNet.weights i j = (!![(0 : ℝ), 1; 1, 0] : Matrix _ _ ℝ) i j := rfl

/-- Threshold entry formula for `suboptimalFixedPointNet`. -/
@[simp, grind =]
theorem suboptimalFixedPointNet_threshold (i : Fin 2) :
    suboptimalFixedPointNet.threshold i = (![0, -(1 / 2 : ℝ)] : Fin 2 → ℝ) i := rfl

/-- **Non-Global Local-Optimum Witness**: `suboptimalFixedPointNet` is well-formed and admits the
fixed point `![-1, -1]` (hence `convergeFrom ![-1, -1] = ![-1, -1]` and `IsOneFlipLocalMin`), which
is strictly suboptimal relative to the global minimum `![1, 1]` (`-3/2 < -1/2`). -/
theorem suboptimalFixedPointNet_witness :
    suboptimalFixedPointNet.IsWellFormed ∧
      suboptimalFixedPointNet.IsFixedPoint ![-1, -1] ∧
      suboptimalFixedPointNet.convergeFrom ![-1, -1] = ![-1, -1] ∧
      ¬ suboptimalFixedPointNet.IsGlobalMin ![-1, -1] := by
  have hW : suboptimalFixedPointNet.IsWellFormed := by
    rw [HopfieldNet.isWellFormed_iff, HopfieldNet.isSymmetric_iff, HopfieldNet.isHollow_iff]
    refine ⟨?_, fun i ↦ by fin_cases i <;> simp⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hfp : suboptimalFixedPointNet.IsFixedPoint ![-1, -1] := by
    rw [suboptimalFixedPointNet.isFixedPoint_iff_bipolarSign]
    intro i
    rw [suboptimalFixedPointNet.localField_eq_sum]
    fin_cases i <;>
      simp only [Fin.sum_univ_two, suboptimalFixedPointNet_weights,
        suboptimalFixedPointNet_threshold, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, bipolarSign_apply] <;>
      norm_num
  have hconv : suboptimalFixedPointNet.convergeFrom ![-1, -1] = ![-1, -1] := by
    rw [HopfieldNet.convergeFrom_def]
    exact Function.iterate_fixed
      (suboptimalFixedPointNet.asyncStep_of_forall_eq
        ((suboptimalFixedPointNet.isFixedPoint_iff _).mp hfp).2) _
  have hnotg : ¬ suboptimalFixedPointNet.IsGlobalMin ![-1, -1] := fun hg ↦ by
    have hle := hg.energy_le (s' := ![1, 1]) (fun i ↦ by fin_cases i <;> simp)
    rw [suboptimalFixedPointNet.energy_eq_sum, suboptimalFixedPointNet.energy_eq_sum] at hle
    simp only [Fin.sum_univ_two, suboptimalFixedPointNet_weights,
      suboptimalFixedPointNet_threshold, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
    norm_num at hle
  exact ⟨hW, hfp, hconv, hnotg⟩

end Witnesses

end Papers.arxiv_2211_02653
