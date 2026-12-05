module

/-
Source paper attribution (adapted work):
Justin Dumouchelle, Rahul Patel, Elias B. Khalil, and Merve Bodur, "Neur2SP: Neural Two-Stage
Stochastic Programming," arXiv:2205.12006v2 (2022), https://arxiv.org/abs/2205.12006.
Copyright (c) 2022 Justin Dumouchelle, Rahul Patel, Elias B. Khalil, and Merve Bodur. Licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties;
see Section 5 disclaimer of warranties).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source paper.
No endorsement by the original authors or licensor is implied. See README.md.
-/

public import PaperLib.Optimization.InputConvexNetwork.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing

/-!
# Embedding ReLU Multilayer Perceptrons into Mixed-Integer Programs

Formalizes Section 2.2 ("Embedding Neural Networks into MIPs") of Justin Dumouchelle, Rahul Patel,
Elias B. Khalil, and Merve Bodur, *Neur2SP: Neural Two-Stage Stochastic Programming*
(`arXiv:2205.12006v2`).

## Main declarations

- **Scalar-output ReLU multilayer perceptrons**:
  - `Papers.arxiv_2205_12006.reluScalarWidth`, `Papers.arxiv_2205_12006.reluScalarMLPSpec`:
    scalar-output ReLU architecture specification on `TauCeti.Neuromanifold.MLPSpec ℝ (ℓ + 1)` with
    input width `d₀`, hidden widths `d : Fin ℓ → ℕ`, and output width `1`.
  - `Papers.arxiv_2205_12006.ReluMLPParams`: cast-free parameter structure
    `(W^0, b^0, W^m, b^m, W^ℓ, b^ℓ)` for scalar-output ReLU networks with `ℓ + 1` hidden layers,
    equipped with forward hidden activations `ReluMLPParams.evalHidden`, pre-activations
    `ReluMLPParams.preAct`, scalar prediction `ReluMLPParams.eval`, parameter equivalence
    `ReluMLPParams.equivMLPSpecParams` with `(reluScalarMLPSpec d₀ d).Parameters`, realization
    agreement `ReluMLPParams.realize_toMLPSpecParams_eq`, continuity theorems
    `ReluMLPParams.continuous_evalHidden` and `ReluMLPParams.continuous_eval`, and multi-layer
    indicator feasibility `ReluMLPParams.IsIndicatorFeasible`.
  - `Papers.arxiv_2205_12006.totalHiddenUnits`: total hidden neuron count `H = ∑ m, d m`.
- **Fischetti–Jo indicator-constraint ReLU MIP encoding**:
  - `Papers.arxiv_2205_12006.IsReluIndicatorNeuron`: single-unit ReLU MIP constraints
    `a = hHat - hCheck`, `z = 1 → hHat ≤ 0`, `z = 0 → hCheck ≤ 0`, `0 ≤ hHat`, `0 ≤ hCheck`,
    `IsBinary z`, bridged to equality-consequent form (`isReluIndicatorNeuron_iff_eq_zero`) and
    `Optimization.IndUpper` (`isReluIndicatorNeuron_iff_indUpper`).
  - Disjunctive complementarity (`IsReluIndicatorNeuron.eq_zero_or_eq_zero`,
    `IsReluIndicatorNeuron.mul_eq_zero`), sign-regime characterization
    (`IsReluIndicatorNeuron.of_pos`, `IsReluIndicatorNeuron.of_neg`,
    `IsReluIndicatorNeuron.of_zero`), exact ReLU soundness and completeness
    (`IsReluIndicatorNeuron.eq_relu`, `IsReluIndicatorNeuron.slack_eq_relu_neg`,
    `exists_isReluIndicatorNeuron`, `exists_z_isReluIndicatorNeuron_iff`,
    `exists_isReluIndicatorNeuron_iff`), and LP-relaxation separation
    (`exists_fractional_not_eq_relu`).
- **Big-$M$ translation and bound sharpness**:
  - `Papers.arxiv_2205_12006.IsFischettiJoBigMNeuron`: Big-$M$ translation
    `hHat ≤ MPlus * (1 - z)` and `hCheck ≤ MMinus * z`, bridged to `Optimization.IsReluBigMNeuron`
    (`isFischettiJoBigMNeuron_iff_isReluBigMNeuron`) and `Optimization.BigMUpper`
    (`isFischettiJoBigMNeuron_iff_bigMUpper`).
  - Unconditional soundness (`IsFischettiJoBigMNeuron.isReluIndicatorNeuron`,
    `IsFischettiJoBigMNeuron.eq_relu`, `IsFischettiJoBigMNeuron.slack_eq_relu_neg`), equivalence
    under valid bounds (`isFischettiJoBigMNeuron_iff_isReluIndicatorNeuron_of_bounds`), and sharp
    feasibility characterization (`exists_isFischettiJoBigMNeuron_of_bounds`,
    `exists_isFischettiJoBigMNeuron_iff_of_nonneg`, `not_exists_isFischettiJoBigMNeuron_of_gt`,
    `not_exists_isFischettiJoBigMNeuron_of_lt`).

## Source correspondence

Corresponds to `sections/02_prelim.tex` (`\label{sec:nn_to_mip}`,
lines 69–108), with forward links to `sections/03_related_work.tex` (line 8) and
`sections/04_methodology.tex` (`\label{sec:methodology_embed}`, lines 112–145):

- Section 2.2 lines 72–91 and Equation (1) (`\label{eq:activation}`): `reluScalarWidth`,
  `reluScalarMLPSpec`, `ReluMLPParams`, `ReluMLPParams.evalHidden`,
  `ReluMLPParams.evalHidden_zero_apply`, `ReluMLPParams.evalHidden_succ_apply`,
  `ReluMLPParams.preAct`, `ReluMLPParams.eval`, `ReluMLPParams.toMLPSpecParams`,
  `ReluMLPParams.equivMLPSpecParams`, `ReluMLPParams.realize_toMLPSpecParams_eq`,
  `totalHiddenUnits`. Following standard matrix-vector multiplication and line 91 ("the element at
  the $j$-th row and $i$-th column of $W^{m-1}$"), `W` is indexed by output row `j` and input
  column `i` (`Matrix (Fin d_out) (Fin d_in) ℝ`).
- Equations (2a)–(2e) (`\label{eq:re_hu}`, `\label{eq:re_hz}`, `\label{eq:re_sz}`,
  `\label{eq:re_hs}`, `\label{eq:re_z}`) and Section 2.2 lines 105–108:
  `IsReluIndicatorNeuron`, `isReluIndicatorNeuron_iff_eq_zero`,
  `isReluIndicatorNeuron_iff_indUpper`, `IsReluIndicatorNeuron.eq_zero_or_eq_zero`,
  `IsReluIndicatorNeuron.mul_eq_zero`, `IsReluIndicatorNeuron.of_pos`,
  `IsReluIndicatorNeuron.of_neg`, `IsReluIndicatorNeuron.of_zero`,
  `IsReluIndicatorNeuron.eq_relu`, `IsReluIndicatorNeuron.slack_eq_relu_neg`,
  `exists_isReluIndicatorNeuron`, `exists_z_isReluIndicatorNeuron_iff`,
  `exists_isReluIndicatorNeuron_iff`, `exists_fractional_not_eq_relu`,
  `ReluMLPParams.IsIndicatorFeasible`, `ReluMLPParams.evalHidden_eq_of_isIndicatorFeasible`,
  `ReluMLPParams.exists_isIndicatorFeasible`.
- Section 2.2 line 104 and Section 3 line 8 (Big-$M$ translation and bound sensitivity):
  `IsFischettiJoBigMNeuron`, `isFischettiJoBigMNeuron_iff_isReluBigMNeuron`,
  `isFischettiJoBigMNeuron_iff_bigMUpper`, `IsFischettiJoBigMNeuron.isReluIndicatorNeuron`,
  `isFischettiJoBigMNeuron_iff_isReluIndicatorNeuron_of_bounds`,
  `exists_isFischettiJoBigMNeuron_of_bounds`, `exists_isFischettiJoBigMNeuron_iff_of_nonneg`,
  `not_exists_isFischettiJoBigMNeuron_of_gt`, `not_exists_isFischettiJoBigMNeuron_of_lt`.
-/

@[expose] public section

open Matrix Optimization

namespace Papers.arxiv_2205_12006

/-! ### 1. Scalar-Output ReLU Multilayer Perceptron (`reluScalarMLPSpec`, `ReluMLPParams`) -/

section ReluMLP

/-- Layer-width schedule for a scalar-output multilayer perceptron with input dimension `d₀`,
`ℓ` hidden layers of widths `d : Fin ℓ → ℕ`, and output dimension `1`. -/
def reluScalarWidth {ℓ : ℕ} (d₀ : ℕ) (d : Fin ℓ → ℕ) : Fin (ℓ + 2) → ℕ :=
  Fin.cases d₀ (Fin.lastCases 1 d)

theorem reluScalarWidth_def {ℓ : ℕ} (d₀ : ℕ) (d : Fin ℓ → ℕ) :
    reluScalarWidth d₀ d = Fin.cases d₀ (Fin.lastCases 1 d) := rfl

@[simp, grind =]
theorem reluScalarWidth_zero {ℓ : ℕ} (d₀ : ℕ) (d : Fin ℓ → ℕ) :
    reluScalarWidth d₀ d 0 = d₀ := rfl

@[simp, grind =]
theorem reluScalarWidth_castSucc_succ {ℓ : ℕ} (d₀ : ℕ) (d : Fin ℓ → ℕ) (m : Fin ℓ) :
    reluScalarWidth d₀ d m.castSucc.succ = d m := by simp [reluScalarWidth_def]

@[simp, grind =]
theorem reluScalarWidth_last {ℓ : ℕ} (d₀ : ℕ) (d : Fin ℓ → ℕ) :
    reluScalarWidth d₀ d (Fin.last (ℓ + 1)) = 1 := by
  change Fin.cases d₀ (Fin.lastCases 1 d) (Fin.last ℓ).succ = 1
  rw [Fin.cases_succ, Fin.lastCases_last]

/-- The terminal scalar output layer of `reluScalarWidth d₀ d` has width `1 ≠ 0`. -/
instance instNeZeroReluScalarWidthLast {ℓ : ℕ} (d₀ : ℕ) (d : Fin ℓ → ℕ) :
    NeZero (reluScalarWidth d₀ d (Fin.last (ℓ + 1))) :=
  ⟨by rw [reluScalarWidth_last]; exact one_ne_zero⟩

/-- Canonical `TauCeti.Neuromanifold.MLPSpec` for a scalar-output ReLU network of depth `ℓ + 1`
with input width `d₀`, `ℓ` hidden ReLU layers of widths `d`, and affine output width `1`. -/
noncomputable def reluScalarMLPSpec {ℓ : ℕ} (d₀ : ℕ) (d : Fin ℓ → ℕ) :
    TauCeti.Neuromanifold.MLPSpec ℝ (ℓ + 1) where
  width := reluScalarWidth d₀ d
  activation _ := Real.relu

theorem reluScalarMLPSpec_def {ℓ : ℕ} (d₀ : ℕ) (d : Fin ℓ → ℕ) :
    reluScalarMLPSpec d₀ d = { width := reluScalarWidth d₀ d, activation := fun _ ↦ Real.relu } :=
  rfl

@[simp, grind =]
theorem reluScalarMLPSpec_width {ℓ : ℕ} (d₀ : ℕ) (d : Fin ℓ → ℕ) :
    (reluScalarMLPSpec d₀ d).width = reluScalarWidth d₀ d := rfl

@[simp, grind =]
theorem reluScalarMLPSpec_activation {ℓ : ℕ} (d₀ : ℕ) (d : Fin ℓ → ℕ) (m : Fin ((ℓ + 1) - 1)) :
    (reluScalarMLPSpec d₀ d).activation m = Real.relu := rfl

/-- The terminal output layer of `reluScalarMLPSpec d₀ d` has width `1 ≠ 0`, enabling `0` indexing
of `(reluScalarMLPSpec d₀ d).realize`. -/
instance instNeZeroReluScalarMLPSpecWidthLast {ℓ : ℕ} (d₀ : ℕ) (d : Fin ℓ → ℕ) :
    NeZero ((reluScalarMLPSpec d₀ d).width (Fin.last (ℓ + 1))) :=
  instNeZeroReluScalarWidthLast d₀ d

/-- Total number of hidden units `H = ∑ m, d m` across `ℓ` hidden layers. -/
def totalHiddenUnits {ℓ : ℕ} (d : Fin ℓ → ℕ) : ℕ := ∑ m : Fin ℓ, d m

theorem totalHiddenUnits_def {ℓ : ℕ} (d : Fin ℓ → ℕ) : totalHiddenUnits d = ∑ m : Fin ℓ, d m := rfl

@[simp, grind =]
theorem totalHiddenUnits_zero (d : Fin 0 → ℕ) : totalHiddenUnits d = 0 := by
  simp [totalHiddenUnits_def]

@[simp, grind =]
theorem totalHiddenUnits_cons {ℓ : ℕ} (d₁ : ℕ) (d : Fin ℓ → ℕ) :
    totalHiddenUnits (Fin.cons d₁ d) = d₁ + totalHiddenUnits d := by
  simp [totalHiddenUnits_def, Fin.sum_univ_succ]

@[simp, grind =]
theorem totalHiddenUnits_snoc {ℓ : ℕ} (d : Fin ℓ → ℕ) (dLast : ℕ) :
    totalHiddenUnits (Fin.snoc d dLast) = totalHiddenUnits d + dLast := by
  simp [totalHiddenUnits_def, Fin.sum_univ_castSucc]

@[simp]
theorem totalHiddenUnits_const (ℓ w : ℕ) : totalHiddenUnits (fun _ : Fin ℓ ↦ w) = ℓ * w := by
  simp [totalHiddenUnits_def]

/-- Cast-free affine parameter bundle for a scalar-output ReLU multilayer perceptron with input
dimension `d₀` and `ℓ + 1` hidden ReLU layers of widths `d : Fin (ℓ + 1) → ℕ`:
`h^1 = ReLU(W^0 α + b^0)`, `h^{m+1} = ReLU(W^m h^m + b^m)`, and `β = W^ℓ h^ℓ + b^ℓ`. -/
@[ext]
structure ReluMLPParams (d₀ ℓ : ℕ) (d : Fin (ℓ + 1) → ℕ) where
  /-- Input-to-first-hidden-layer weight matrix `W^0`. -/
  inputWeight : Matrix (Fin (d 0)) (Fin d₀) ℝ
  /-- First hidden layer bias vector `b^0`. -/
  inputBias : Fin (d 0) → ℝ
  /-- Inter-hidden-layer weight matrices `W^m` for `m : Fin ℓ`. -/
  hiddenWeight : (m : Fin ℓ) → Matrix (Fin (d m.succ)) (Fin (d m.castSucc)) ℝ
  /-- Inter-hidden-layer bias vectors `b^m` for `m : Fin ℓ`. -/
  hiddenBias : (m : Fin ℓ) → Fin (d m.succ) → ℝ
  /-- Output layer weight vector `W^ℓ`. -/
  outputWeight : Fin (d (Fin.last ℓ)) → ℝ
  /-- Scalar output layer bias `b^ℓ`. -/
  outputBias : ℝ

namespace ReluMLPParams

variable {d₀ ℓ : ℕ} {d : Fin (ℓ + 1) → ℕ}

/-- Forward hidden-layer activations `h : (m : Fin (ℓ + 1)) → Fin (d m) → ℝ` defined recursively
by `h 0 = ReLU(W^0 α + b^0)` and `h (m + 1) = ReLU(W^m (h m) + b^m)`. -/
noncomputable def evalHidden (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) :
    (m : Fin (ℓ + 1)) → Fin (d m) → ℝ :=
  Fin.induction
    (fun j ↦ Real.relu ((θ.inputWeight *ᵥ α + θ.inputBias) j))
    (fun m h j ↦ Real.relu ((θ.hiddenWeight m *ᵥ h + θ.hiddenBias m) j))

theorem evalHidden_def (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) :
    θ.evalHidden α =
      Fin.induction
        (fun j ↦ Real.relu ((θ.inputWeight *ᵥ α + θ.inputBias) j))
        (fun m h j ↦ Real.relu ((θ.hiddenWeight m *ᵥ h + θ.hiddenBias m) j)) := rfl

@[simp, grind =]
theorem evalHidden_zero (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) :
    θ.evalHidden α 0 = fun j ↦ Real.relu ((θ.inputWeight *ᵥ α + θ.inputBias) j) :=
  Fin.induction_zero ..

@[simp, grind =]
theorem evalHidden_succ (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) (m : Fin ℓ) :
    θ.evalHidden α m.succ =
      fun j ↦ Real.relu ((θ.hiddenWeight m *ᵥ θ.evalHidden α m.castSucc + θ.hiddenBias m) j) :=
  Fin.induction_succ ..

/-- Coordinatewise formula for the first hidden layer:
`h_j^1 = ReLU(∑ i, W^0_{j,i} α_i + b^0_j)`. -/
theorem evalHidden_zero_apply (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) (j : Fin (d 0)) :
    θ.evalHidden α 0 j = Real.relu (∑ i : Fin d₀, θ.inputWeight j i * α i + θ.inputBias j) := by
  simp only [evalHidden_zero, Pi.add_apply, mulVec, dotProduct]

/-- Coordinatewise formula for hidden layer `m.succ`:
`h_j^{m+1} = ReLU(∑ i, W^m_{j,i} h_i^m + b^m_j)`. -/
theorem evalHidden_succ_apply (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) (m : Fin ℓ)
    (j : Fin (d m.succ)) :
    θ.evalHidden α m.succ j =
      Real.relu (∑ i : Fin (d m.castSucc),
        θ.hiddenWeight m j i * θ.evalHidden α m.castSucc i + θ.hiddenBias m j) := by
  simp only [evalHidden_succ, Pi.add_apply, mulVec, dotProduct]

/-- Pre-activation vector at hidden layer `m : Fin (ℓ + 1)`: `W^0 α + b^0` at `m = 0` and
`W^m (h m) + b^m` at `m.succ`. -/
noncomputable def preAct (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) :
    (m : Fin (ℓ + 1)) → Fin (d m) → ℝ :=
  Fin.cases
    (θ.inputWeight *ᵥ α + θ.inputBias)
    (fun m ↦ θ.hiddenWeight m *ᵥ θ.evalHidden α m.castSucc + θ.hiddenBias m)

theorem preAct_def (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) :
    θ.preAct α =
      Fin.cases
        (θ.inputWeight *ᵥ α + θ.inputBias)
        (fun m ↦ θ.hiddenWeight m *ᵥ θ.evalHidden α m.castSucc + θ.hiddenBias m) := rfl

@[simp, grind =]
theorem preAct_zero (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) :
    θ.preAct α 0 = θ.inputWeight *ᵥ α + θ.inputBias := Fin.cases_zero ..

@[simp, grind =]
theorem preAct_succ (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) (m : Fin ℓ) :
    θ.preAct α m.succ = θ.hiddenWeight m *ᵥ θ.evalHidden α m.castSucc + θ.hiddenBias m :=
  Fin.cases_succ ..

/-- Coordinatewise formula for the first hidden pre-activation. -/
theorem preAct_zero_apply (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) (j : Fin (d 0)) :
    θ.preAct α 0 j = ∑ i : Fin d₀, θ.inputWeight j i * α i + θ.inputBias j := by
  simp only [preAct_zero, Pi.add_apply, mulVec, dotProduct]

/-- Coordinatewise formula for the hidden pre-activation at layer `m.succ`. -/
theorem preAct_succ_apply (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) (m : Fin ℓ)
    (j : Fin (d m.succ)) :
    θ.preAct α m.succ j =
      ∑ i : Fin (d m.castSucc),
        θ.hiddenWeight m j i * θ.evalHidden α m.castSucc i + θ.hiddenBias m j := by
  simp only [preAct_succ, Pi.add_apply, mulVec, dotProduct]

/-- Every hidden unit activation is `Real.relu` of the corresponding pre-activation coordinate. -/
theorem evalHidden_eq_relu_preAct (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ)
    (m : Fin (ℓ + 1)) (j : Fin (d m)) :
    θ.evalHidden α m j = Real.relu (θ.preAct α m j) := by
  cases m using Fin.cases with
  | zero => simp only [evalHidden_zero, preAct_zero]
  | succ m => simp only [evalHidden_succ, preAct_succ]

/-- Every hidden layer vector equals `Real.relu` composed coordinatewise with `preAct`. -/
theorem evalHidden_eq_comp_preAct (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) (m : Fin (ℓ + 1)) :
    θ.evalHidden α m = Real.relu ∘ θ.preAct α m := by
  ext j; exact θ.evalHidden_eq_relu_preAct α m j

/-- Scalar prediction `β = W^ℓ ⬝ᵥ h^ℓ + b^ℓ` of the ReLU multilayer perceptron. -/
noncomputable def eval (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) : ℝ :=
  θ.outputWeight ⬝ᵥ θ.evalHidden α (Fin.last ℓ) + θ.outputBias

theorem eval_def (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) :
    θ.eval α = θ.outputWeight ⬝ᵥ θ.evalHidden α (Fin.last ℓ) + θ.outputBias := rfl

/-- Explicit coordinate sum expansion of the scalar network output `θ.eval α`. -/
theorem eval_eq_sum_add (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) :
    θ.eval α =
      ∑ i : Fin (d (Fin.last ℓ)), θ.outputWeight i * θ.evalHidden α (Fin.last ℓ) i +
        θ.outputBias := by
  simp only [eval_def, dotProduct]

/-- Canonical conversion from `ReluMLPParams d₀ ℓ d` to `(reluScalarMLPSpec d₀ d).Parameters` on
`TauCeti.Neuromanifold.MLPSpec ℝ (ℓ + 2)`. -/
noncomputable def toMLPSpecParams (θ : ReluMLPParams d₀ ℓ d) :
    (reluScalarMLPSpec d₀ d).Parameters :=
  Fin.cases
    (Matrix.of fun r c ↦ θ.inputWeight (r.cast (reluScalarWidth_castSucc_succ d₀ d 0)) c,
      fun r ↦ θ.inputBias (r.cast (reluScalarWidth_castSucc_succ d₀ d 0)))
    (Fin.lastCases
      (Matrix.of fun _ c ↦ θ.outputWeight (c.cast (by rw [Fin.castSucc_succ]; simp)),
        fun _ ↦ θ.outputBias)
      (fun m ↦
        (Matrix.of fun r c ↦
          θ.hiddenWeight m (r.cast (by
            rw [← Fin.castSucc_succ m, reluScalarMLPSpec_width, reluScalarWidth_castSucc_succ]))
            (c.cast (by rw [Fin.castSucc_succ]; simp)),
          fun r ↦ θ.hiddenBias m (r.cast (by
            rw [← Fin.castSucc_succ m, reluScalarMLPSpec_width, reluScalarWidth_castSucc_succ])))))

@[simp]
theorem toMLPSpecParams_zero (θ : ReluMLPParams d₀ ℓ d) :
    θ.toMLPSpecParams 0 =
      (Matrix.of fun r c ↦ θ.inputWeight (r.cast (reluScalarWidth_castSucc_succ d₀ d 0)) c,
        fun r ↦ θ.inputBias (r.cast (reluScalarWidth_castSucc_succ d₀ d 0))) := Fin.cases_zero ..

@[simp]
theorem toMLPSpecParams_castSucc_succ (θ : ReluMLPParams d₀ ℓ d) (m : Fin ℓ) :
    θ.toMLPSpecParams m.castSucc.succ =
      (Matrix.of fun r c ↦
        θ.hiddenWeight m (r.cast (by
          rw [← Fin.castSucc_succ m, reluScalarMLPSpec_width, reluScalarWidth_castSucc_succ]))
          (c.cast (by rw [Fin.castSucc_succ]; simp)),
        fun r ↦ θ.hiddenBias m (r.cast (by
          rw [← Fin.castSucc_succ m, reluScalarMLPSpec_width,
            reluScalarWidth_castSucc_succ]))) := by
  unfold toMLPSpecParams; rw [Fin.cases_succ, Fin.lastCases_castSucc]

private lemma toMLPSpecParams_eq_of_eq_succ_last (θ : ReluMLPParams d₀ ℓ d)
    {i : Fin (ℓ + 2)} (hi : (Fin.last ℓ).succ = i)
    (hw : (reluScalarMLPSpec d₀ d).width i.castSucc = d (Fin.last ℓ)) :
    θ.toMLPSpecParams i =
      (Matrix.of fun _ c ↦ θ.outputWeight (c.cast hw), fun _ ↦ θ.outputBias) := by
  subst hi; unfold toMLPSpecParams; rw [Fin.cases_succ, Fin.lastCases_last]

@[simp]
theorem toMLPSpecParams_last (θ : ReluMLPParams d₀ ℓ d) :
    θ.toMLPSpecParams (Fin.last (ℓ + 1)) =
      (Matrix.of fun _ c ↦
        θ.outputWeight (c.cast (by rw [← Fin.succ_last, Fin.castSucc_succ]; simp)),
        fun _ ↦ θ.outputBias) :=
  toMLPSpecParams_eq_of_eq_succ_last θ (Fin.succ_last ℓ) _

/-- Inverse conversion from `(reluScalarMLPSpec d₀ d).Parameters` back to `ReluMLPParams d₀ ℓ d`. -/
noncomputable def ofMLPSpecParams (φ : (reluScalarMLPSpec d₀ d).Parameters) :
    ReluMLPParams d₀ ℓ d where
  inputWeight := Matrix.of fun r c ↦
    (φ 0).1 (r.cast (reluScalarWidth_castSucc_succ d₀ d 0).symm) c
  inputBias := fun r ↦ (φ 0).2 (r.cast (reluScalarWidth_castSucc_succ d₀ d 0).symm)
  hiddenWeight m := Matrix.of fun r c ↦
    (φ m.castSucc.succ).1 (r.cast (by
      rw [← Fin.castSucc_succ m, reluScalarMLPSpec_width, reluScalarWidth_castSucc_succ]))
      (c.cast (by rw [Fin.castSucc_succ]; simp))
  hiddenBias m := fun r ↦
    (φ m.castSucc.succ).2 (r.cast (by
      rw [← Fin.castSucc_succ m, reluScalarMLPSpec_width, reluScalarWidth_castSucc_succ]))
  outputWeight c :=
    (φ (Fin.last (ℓ + 1))).1 ((0 : Fin 1).cast (by simp))
      (c.cast (by rw [← Fin.succ_last, Fin.castSucc_succ]; simp))
  outputBias := (φ (Fin.last (ℓ + 1))).2 ((0 : Fin 1).cast (by simp))

@[simp, grind =]
theorem ofMLPSpecParams_toMLPSpecParams (θ : ReluMLPParams d₀ ℓ d) :
    ofMLPSpecParams θ.toMLPSpecParams = θ := by
  ext
  · simp only [ofMLPSpecParams, toMLPSpecParams_zero, of_apply]
    exact congrArg (θ.inputWeight · _) (Fin.ext rfl)
  · simp only [ofMLPSpecParams, toMLPSpecParams_zero]; exact congrArg θ.inputBias (Fin.ext rfl)
  · simp only [ofMLPSpecParams, toMLPSpecParams_castSucc_succ, of_apply]
    exact congrArg₂ (θ.hiddenWeight _) (Fin.ext rfl) (Fin.ext rfl)
  · simp only [ofMLPSpecParams, toMLPSpecParams_castSucc_succ]
    exact congrArg (θ.hiddenBias _) (Fin.ext rfl)
  · simp only [ofMLPSpecParams, toMLPSpecParams_last, of_apply]
    exact congrArg θ.outputWeight (Fin.ext rfl)
  · simp only [ofMLPSpecParams, toMLPSpecParams_last]

@[simp, grind =]
theorem toMLPSpecParams_ofMLPSpecParams (φ : (reluScalarMLPSpec d₀ d).Parameters) :
    (ofMLPSpecParams φ).toMLPSpecParams = φ := by
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [toMLPSpecParams_zero]
    refine Prod.ext ?_ ?_
    · ext r c; simp only [ofMLPSpecParams, of_apply]; exact congrArg ((φ 0).1 · c) (Fin.ext rfl)
    · ext r; simp only [ofMLPSpecParams]; exact congrArg (φ 0).2 (Fin.ext rfl)
  | succ k =>
    cases k using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, toMLPSpecParams_last]
      have hSub : ∀ r : Fin ((reluScalarMLPSpec d₀ d).width (Fin.last (ℓ + 1)).succ),
          r = ((0 : Fin 1).cast (by
            rw [Fin.succ_last, reluScalarMLPSpec_width, reluScalarWidth_last])) := fun r ↦ by
        ext
        have hr := r.isLt
        have hw : (reluScalarMLPSpec d₀ d).width (Fin.last (ℓ + 1)).succ = 1 := by
          rw [Fin.succ_last, reluScalarMLPSpec_width, reluScalarWidth_last]
        simp only [Fin.val_cast, Fin.val_zero]; omega
      refine Prod.ext ?_ ?_
      · ext r c; simp only [ofMLPSpecParams, of_apply, Fin.cast_cast, Fin.cast_eq_self]
        rw [← hSub r]
      · ext r; simp only [ofMLPSpecParams]; rw [← hSub r]
    | cast m =>
      rw [toMLPSpecParams_castSucc_succ]
      refine Prod.ext ?_ ?_
      · ext r c; simp only [ofMLPSpecParams, of_apply]
        exact congrArg₂ (φ m.castSucc.succ).1 (Fin.ext rfl) (Fin.ext rfl)
      · ext r; simp only [ofMLPSpecParams]; exact congrArg (φ m.castSucc.succ).2 (Fin.ext rfl)

/-- Exact bijection between `ReluMLPParams d₀ ℓ d` and `(reluScalarMLPSpec d₀ d).Parameters`. -/
noncomputable def equivMLPSpecParams :
    ReluMLPParams d₀ ℓ d ≃ (reluScalarMLPSpec d₀ d).Parameters where
  toFun := toMLPSpecParams
  invFun := ofMLPSpecParams
  left_inv := ofMLPSpecParams_toMLPSpecParams
  right_inv := toMLPSpecParams_ofMLPSpecParams

@[simp, grind =]
theorem equivMLPSpecParams_apply (θ : ReluMLPParams d₀ ℓ d) :
    equivMLPSpecParams θ = θ.toMLPSpecParams := rfl

@[simp, grind =]
theorem equivMLPSpecParams_symm_apply (φ : (reluScalarMLPSpec d₀ d).Parameters) :
    equivMLPSpecParams.symm φ = ofMLPSpecParams φ := rfl

private lemma evalPrefix_congr_idx {L : ℕ} {A : TauCeti.Neuromanifold.MLPSpec ℝ L}
    (φ : A.Parameters) (x : Fin (A.width 0) → ℝ) {i₁ i₂ : Fin (L + 1)} (h : i₁ = i₂)
    {n : ℕ} (hw₁ : A.width i₁ = n) (hw₂ : A.width i₂ = n) (j : Fin n) :
    A.evalPrefix φ x i₁ (j.cast hw₁.symm) = A.evalPrefix φ x i₂ (j.cast hw₂.symm) := by
  subst h; rfl

/-- Inverse-indexed hidden-prefix agreement: `θ.evalHidden α k j` equals the corresponding
coordinate of `(reluScalarMLPSpec d₀ d).evalPrefix θ.toMLPSpecParams α k.castSucc.succ`. -/
theorem evalHidden_eq_evalPrefix_toMLPSpecParams (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ)
    (k : Fin (ℓ + 1)) (j : Fin (d k)) :
    θ.evalHidden α k j =
      (reluScalarMLPSpec d₀ d).evalPrefix θ.toMLPSpecParams α k.castSucc.succ
        (j.cast (by rw [reluScalarMLPSpec_width, reluScalarWidth_castSucc_succ])) := by
  let α' : Fin ((reluScalarMLPSpec d₀ d).width 0) → ℝ := α
  change θ.evalHidden α k j =
    (reluScalarMLPSpec d₀ d).evalPrefix θ.toMLPSpecParams α' k.castSucc.succ
      (j.cast (by rw [reluScalarMLPSpec_width, reluScalarWidth_castSucc_succ]))
  induction k using Fin.induction with
  | zero =>
    have hidx : (0 : Fin (ℓ + 1)).castSucc.succ = (0 : Fin (ℓ + 2)).succ := rfl
    have hw₁ : (reluScalarMLPSpec d₀ d).width (0 : Fin (ℓ + 1)).castSucc.succ = d 0 := by
      rw [reluScalarMLPSpec_width, reluScalarWidth_castSucc_succ]
    rw [evalPrefix_congr_idx θ.toMLPSpecParams α' hidx hw₁ hw₁ j,
      (reluScalarMLPSpec d₀ d).evalPrefix_succ θ.toMLPSpecParams α' 0]
    dsimp only [Fin.castSucc_zero]
    rw [(reluScalarMLPSpec d₀ d).evalPrefix_zero θ.toMLPSpecParams α']
    have hact : (reluScalarMLPSpec d₀ d).layerActivation 0 = Real.relu := by
      simpa using (reluScalarMLPSpec d₀ d).layerActivation_castSucc 0
    rw [hact, evalHidden_zero]; dsimp only; congr 1
  | succ m ih =>
    have hidx : m.succ.castSucc.succ = m.castSucc.succ.succ := by rw [Fin.castSucc_succ]
    have hw₁ : (reluScalarMLPSpec d₀ d).width m.succ.castSucc.succ = d m.succ := by
      rw [reluScalarMLPSpec_width, reluScalarWidth_castSucc_succ]
    have hw₂ : (reluScalarMLPSpec d₀ d).width m.castSucc.succ.succ = d m.succ := hidx ▸ hw₁
    rw [evalPrefix_congr_idx θ.toMLPSpecParams α' hidx hw₁ hw₂ j,
      (reluScalarMLPSpec d₀ d).evalPrefix_succ θ.toMLPSpecParams α' m.castSucc.succ]
    have hact : (reluScalarMLPSpec d₀ d).layerActivation m.castSucc.succ = Real.relu := by
      rw [← Fin.castSucc_succ m]
      exact ((reluScalarMLPSpec d₀ d).layerActivation_castSucc m.succ).trans
        (reluScalarMLPSpec_activation d₀ d m.succ)
    rw [hact, evalHidden_succ]; dsimp only; congr 1
    simp only [toMLPSpecParams_castSucc_succ, mulVec, dotProduct, of_apply, Pi.add_apply,
      Fin.cast_cast, Fin.cast_eq_self]
    congr 1
    have hwin : (reluScalarMLPSpec d₀ d).width m.castSucc.succ.castSucc = d m.castSucc := by
      rw [Fin.castSucc_succ, reluScalarMLPSpec_width, reluScalarWidth_castSucc_succ]
    refine (Fintype.sum_equiv (Fin.castOrderIso hwin).toEquiv _ _ fun c ↦ ?_).symm
    simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]; congr 1
    rw [ih (c.cast hwin)]
    have hc_idx : m.castSucc.castSucc.succ = m.castSucc.succ.castSucc :=
      (Fin.castSucc_succ m.castSucc).symm
    have hwin₀ : (reluScalarMLPSpec d₀ d).width m.castSucc.castSucc.succ = d m.castSucc := by
      rw [reluScalarMLPSpec_width, reluScalarWidth_castSucc_succ]
    rw [evalPrefix_congr_idx θ.toMLPSpecParams α' hc_idx hwin₀ hwin (c.cast hwin)]
    simp only [Fin.cast_cast, Fin.cast_eq_self]

/-- Hidden-prefix agreement between `(reluScalarMLPSpec d₀ d).evalPrefix` and
`ReluMLPParams.evalHidden` across all `ℓ + 1` hidden layers. -/
theorem evalPrefix_toMLPSpecParams_castSucc_succ (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ)
    (k : Fin (ℓ + 1)) (j : Fin ((reluScalarMLPSpec d₀ d).width k.castSucc.succ)) :
    (reluScalarMLPSpec d₀ d).evalPrefix θ.toMLPSpecParams α k.castSucc.succ j =
      θ.evalHidden α k (j.cast (reluScalarWidth_castSucc_succ d₀ d k)) := by
  let α' : Fin ((reluScalarMLPSpec d₀ d).width 0) → ℝ := α
  change (reluScalarMLPSpec d₀ d).evalPrefix θ.toMLPSpecParams α' k.castSucc.succ j =
    θ.evalHidden α k (j.cast (reluScalarWidth_castSucc_succ d₀ d k))
  rw [evalHidden_eq_evalPrefix_toMLPSpecParams]
  exact congrArg ((reluScalarMLPSpec d₀ d).evalPrefix θ.toMLPSpecParams α' k.castSucc.succ)
    (Fin.ext rfl)

/-- Exact output agreement between `(reluScalarMLPSpec d₀ d).realize` on
`TauCeti.Neuromanifold.MLPSpec ℝ (ℓ + 2)` and `ReluMLPParams.eval`. -/
theorem realize_toMLPSpecParams_eq (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) :
    (reluScalarMLPSpec d₀ d).realize θ.toMLPSpecParams α 0 = θ.eval α := by
  let α' : Fin ((reluScalarMLPSpec d₀ d).width 0) → ℝ := α
  let r₀ : Fin ((reluScalarMLPSpec d₀ d).width (Fin.last (ℓ + 2))) := 0
  change (reluScalarMLPSpec d₀ d).realize θ.toMLPSpecParams α' r₀ = θ.eval α
  rw [congrFun ((reluScalarMLPSpec d₀ d).realize_succ θ.toMLPSpecParams α') r₀, eval_def]
  simp only [Pi.add_apply, mulVec, dotProduct, toMLPSpecParams_last, of_apply]
  congr 1
  have hwin : (reluScalarMLPSpec d₀ d).width (Fin.last (ℓ + 1)).castSucc = d (Fin.last ℓ) := by
    rw [← Fin.succ_last, Fin.castSucc_succ, reluScalarMLPSpec_width, reluScalarWidth_castSucc_succ]
  refine Fintype.sum_equiv (Fin.castOrderIso hwin).toEquiv _ _ fun c ↦ ?_
  simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]; congr 1
  rw [evalHidden_eq_evalPrefix_toMLPSpecParams θ α (Fin.last ℓ) (c.cast hwin)]
  have hc_idx : (Fin.last ℓ).castSucc.succ = (Fin.last (ℓ + 1)).castSucc := by
    rw [← Fin.succ_last, Fin.castSucc_succ]
  have hwin₀ : (reluScalarMLPSpec d₀ d).width (Fin.last ℓ).castSucc.succ = d (Fin.last ℓ) := by
    rw [reluScalarMLPSpec_width, reluScalarWidth_castSucc_succ]
  rw [evalPrefix_congr_idx θ.toMLPSpecParams α' hc_idx hwin₀ hwin (c.cast hwin)]
  exact congrArg
    ((reluScalarMLPSpec d₀ d).evalPrefix θ.toMLPSpecParams α' (Fin.last (ℓ + 1)).castSucc)
    (Fin.ext rfl)

/-- Forward hidden-layer evaluation `α ↦ θ.evalHidden α m` is continuous for every hidden layer
`m : Fin (ℓ + 1)`. -/
@[fun_prop]
theorem continuous_evalHidden (θ : ReluMLPParams d₀ ℓ d) (m : Fin (ℓ + 1)) :
    Continuous (fun α ↦ θ.evalHidden α m) := by
  induction m using Fin.induction with
  | zero =>
    rw [continuous_pi_iff]; intro j
    rw [funext fun α ↦ θ.evalHidden_zero_apply α j]; fun_prop
  | succ m ih =>
    rw [continuous_pi_iff] at ih ⊢; intro j
    rw [funext fun α ↦ θ.evalHidden_succ_apply α m j]; fun_prop

/-- Pre-activation map `α ↦ θ.preAct α m` is continuous for every hidden layer `m : Fin (ℓ + 1)`. -/
@[fun_prop]
theorem continuous_preAct (θ : ReluMLPParams d₀ ℓ d) (m : Fin (ℓ + 1)) :
    Continuous (fun α ↦ θ.preAct α m) := by
  cases m using Fin.cases with
  | zero =>
    rw [continuous_pi_iff]; intro j
    rw [funext fun α ↦ θ.preAct_zero_apply α j]; fun_prop
  | succ m =>
    have hcont := θ.continuous_evalHidden m.castSucc
    rw [continuous_pi_iff] at hcont ⊢; intro j
    rw [funext fun α ↦ θ.preAct_succ_apply α m j]; fun_prop

/-- Scalar prediction `α ↦ θ.eval α` of a ReLU multilayer perceptron is continuous. -/
@[fun_prop]
theorem continuous_eval (θ : ReluMLPParams d₀ ℓ d) : Continuous θ.eval := by
  have hcont := θ.continuous_evalHidden (Fin.last ℓ)
  rw [continuous_pi_iff] at hcont
  rw [funext θ.eval_eq_sum_add]; fun_prop

end ReluMLPParams

end ReluMLP

/-! ### 2. Fischetti–Jo Indicator-Constraint ReLU MIP Encoding -/

section IndicatorEncoding

/-- Single-neuron Fischetti–Jo indicator-constraint MIP encoding of the ReLU activation
`hHat = max(0, a)` with nonnegative slack `hCheck = max(0, -a)` and binary indicator `z ∈ {0, 1}`:
`a = hHat - hCheck`, `z = 1 → hHat ≤ 0`, `z = 0 → hCheck ≤ 0`, `0 ≤ hHat`, `0 ≤ hCheck`,
and `IsBinary z`. -/
def IsReluIndicatorNeuron (a hHat hCheck z : ℝ) : Prop :=
  a = hHat - hCheck ∧ (z = 1 → hHat ≤ 0) ∧ (z = 0 → hCheck ≤ 0) ∧
    0 ≤ hHat ∧ 0 ≤ hCheck ∧ IsBinary z

theorem isReluIndicatorNeuron_def (a hHat hCheck z : ℝ) :
    IsReluIndicatorNeuron a hHat hCheck z =
      (a = hHat - hCheck ∧ (z = 1 → hHat ≤ 0) ∧ (z = 0 → hCheck ≤ 0) ∧
        0 ≤ hHat ∧ 0 ≤ hCheck ∧ IsBinary z) := rfl

@[simp, grind =]
theorem isReluIndicatorNeuron_iff {a hHat hCheck z : ℝ} :
    IsReluIndicatorNeuron a hHat hCheck z ↔
      a = hHat - hCheck ∧ (z = 1 → hHat ≤ 0) ∧ (z = 0 → hCheck ≤ 0) ∧
        0 ≤ hHat ∧ 0 ≤ hCheck ∧ IsBinary z := Iff.rfl

/-- Equivalence of `IsReluIndicatorNeuron` with the equality-consequent indicator formulation
`z = 1 → hHat = 0` and `z = 0 → hCheck = 0`. -/
theorem isReluIndicatorNeuron_iff_eq_zero {a hHat hCheck z : ℝ} :
    IsReluIndicatorNeuron a hHat hCheck z ↔
      a = hHat - hCheck ∧ (z = 1 → hHat = 0) ∧ (z = 0 → hCheck = 0) ∧
        0 ≤ hHat ∧ 0 ≤ hCheck ∧ IsBinary z := by
  rw [isReluIndicatorNeuron_iff]
  refine ⟨fun ⟨ha, hz1, hz0, hh0, hs0, hbin⟩ ↦
      ⟨ha, fun h1 ↦ le_antisymm (hz1 h1) hh0, fun h0 ↦ le_antisymm (hz0 h0) hs0, hh0, hs0, hbin⟩,
    fun ⟨ha, hz1, hz0, hh0, hs0, hbin⟩ ↦
      ⟨ha, fun h1 ↦ (hz1 h1).le, fun h0 ↦ (hz0 h0).le, hh0, hs0, hbin⟩⟩

/-- Equivalence of `IsReluIndicatorNeuron` with `Optimization.IndUpper` on `z` and `1 - z`. -/
theorem isReluIndicatorNeuron_iff_indUpper {a hHat hCheck z : ℝ} :
    IsReluIndicatorNeuron a hHat hCheck z ↔
      a = hHat - hCheck ∧ IndUpper hHat 0 z ∧ IndUpper hCheck 0 (1 - z) ∧
        0 ≤ hHat ∧ 0 ≤ hCheck ∧ IsBinary z := by
  simp only [isReluIndicatorNeuron_iff, indUpper_iff]
  have hz0 : (1 - z = 1) ↔ (z = 0) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hz0]

/-- Complementarity of the Fischetti–Jo indicator constraints: at most one of `hHat` and `hCheck`
is nonzero. -/
theorem IsReluIndicatorNeuron.eq_zero_or_eq_zero {a hHat hCheck z : ℝ}
    (h : IsReluIndicatorNeuron a hHat hCheck z) : hHat = 0 ∨ hCheck = 0 := by
  obtain ⟨_, hz1, hz0, _, _, hbin⟩ := isReluIndicatorNeuron_iff_eq_zero.mp h
  rcases (isBinary_iff z).mp hbin with hz | hz
  · exact Or.inr (hz0 hz)
  · exact Or.inl (hz1 hz)

/-- Complementarity product form: every feasible tuple satisfies `hHat * hCheck = 0`. -/
theorem IsReluIndicatorNeuron.mul_eq_zero {a hHat hCheck z : ℝ}
    (h : IsReluIndicatorNeuron a hHat hCheck z) : hHat * hCheck = 0 :=
  _root_.mul_eq_zero.mpr h.eq_zero_or_eq_zero

/-- Strict positive pre-activation regime: if `0 < a`, then `0 < hHat`, `hCheck = 0`, `z = 0`,
and `hHat = a`. -/
theorem IsReluIndicatorNeuron.of_pos {a hHat hCheck z : ℝ}
    (h : IsReluIndicatorNeuron a hHat hCheck z) (ha : 0 < a) :
    0 < hHat ∧ hCheck = 0 ∧ z = 0 ∧ hHat = a := by
  obtain ⟨heq, hz1, _, _, hs0, hbin⟩ := isReluIndicatorNeuron_iff_eq_zero.mp h
  rcases h.eq_zero_or_eq_zero with hh | hs
  · linarith
  · have hh_eq : hHat = a := by linarith
    have hz : z = 0 := by
      rcases (isBinary_iff z).mp hbin with hz0 | hz1'
      · exact hz0
      · linarith [hz1 hz1']
    exact ⟨by linarith, hs, hz, hh_eq⟩

/-- Strict negative pre-activation regime: if `a < 0`, then `hHat = 0`, `0 < hCheck`, `z = 1`,
and `hCheck = -a`. -/
theorem IsReluIndicatorNeuron.of_neg {a hHat hCheck z : ℝ}
    (h : IsReluIndicatorNeuron a hHat hCheck z) (ha : a < 0) :
    hHat = 0 ∧ 0 < hCheck ∧ z = 1 ∧ hCheck = -a := by
  obtain ⟨heq, _, hz0, hh0, _, hbin⟩ := isReluIndicatorNeuron_iff_eq_zero.mp h
  rcases h.eq_zero_or_eq_zero with hh | hs
  · have hs_eq : hCheck = -a := by linarith
    have hz : z = 1 := by
      rcases (isBinary_iff z).mp hbin with hz0' | hz1
      · linarith [hz0 hz0']
      · exact hz1
    exact ⟨hh, by linarith, hz, hs_eq⟩
  · linarith

/-- Zero pre-activation regime: if `a = 0`, then both `hHat = 0` and `hCheck = 0`. -/
theorem IsReluIndicatorNeuron.of_zero {a hHat hCheck z : ℝ}
    (h : IsReluIndicatorNeuron a hHat hCheck z) (ha : a = 0) : hHat = 0 ∧ hCheck = 0 := by
  have heq := (isReluIndicatorNeuron_iff.mp h).1
  rcases h.eq_zero_or_eq_zero with hh | hs
  · exact ⟨hh, by linarith⟩
  · exact ⟨by linarith, hs⟩

/-- Exact ReLU soundness: every feasible indicator tuple satisfies `hHat = Real.relu a`. -/
theorem IsReluIndicatorNeuron.eq_relu {a hHat hCheck z : ℝ}
    (h : IsReluIndicatorNeuron a hHat hCheck z) : hHat = Real.relu a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [(h.of_neg ha).1, Real.relu_of_nonpos ha.le]
  · rw [(h.of_zero rfl).1, Real.relu_zero]
  · rw [(h.of_pos ha).2.2.2, Real.relu_of_nonneg ha.le]

/-- Exact slack soundness: every feasible indicator tuple satisfies `hCheck = Real.relu (-a)`. -/
theorem IsReluIndicatorNeuron.slack_eq_relu_neg {a hHat hCheck z : ℝ}
    (h : IsReluIndicatorNeuron a hHat hCheck z) : hCheck = Real.relu (-a) := by
  linarith [(isReluIndicatorNeuron_iff.mp h).1, h.eq_relu, Real.relu_sub_relu_neg a]

/-- Completeness of the Fischetti–Jo indicator encoding: for every pre-activation `a : ℝ`, there
exists a binary variable `z` satisfying
`IsReluIndicatorNeuron a (Real.relu a) (Real.relu (-a)) z`. -/
theorem exists_isReluIndicatorNeuron (a : ℝ) :
    ∃ z, IsReluIndicatorNeuron a (Real.relu a) (Real.relu (-a)) z := by
  by_cases ha : 0 ≤ a
  · refine ⟨0, (Real.relu_sub_relu_neg a).symm, fun h1 ↦ by norm_num at h1,
      fun _ ↦ (Real.relu_of_nonpos (by linarith)).le, Real.relu_nonneg a, Real.relu_nonneg (-a),
      isBinary_zero⟩
  · push Not at ha
    refine ⟨1, (Real.relu_sub_relu_neg a).symm, fun _ ↦ (Real.relu_of_nonpos ha.le).le,
      fun h0 ↦ by norm_num at h0, Real.relu_nonneg a, Real.relu_nonneg (-a), isBinary_one⟩

/-- Joint characterization of `(hHat, hCheck)` after projecting out the binary indicator `z`. -/
theorem exists_z_isReluIndicatorNeuron_iff {a hHat hCheck : ℝ} :
    (∃ z, IsReluIndicatorNeuron a hHat hCheck z) ↔
      hHat = Real.relu a ∧ hCheck = Real.relu (-a) :=
  ⟨fun ⟨_, h⟩ ↦ ⟨h.eq_relu, h.slack_eq_relu_neg⟩,
    fun ⟨hh, hs⟩ ↦ hh ▸ hs ▸ exists_isReluIndicatorNeuron a⟩

/-- Exact projection characterization of the ReLU output `hHat` after projecting out
`(hCheck, z)`. -/
theorem exists_isReluIndicatorNeuron_iff {a hHat : ℝ} :
    (∃ hCheck z, IsReluIndicatorNeuron a hHat hCheck z) ↔ hHat = Real.relu a :=
  ⟨fun ⟨_, _, h⟩ ↦ h.eq_relu,
    fun hh ↦ hh ▸ ⟨Real.relu (-a), exists_isReluIndicatorNeuron a⟩⟩

/-- LP-relaxation separation witness: when `IsBinary z` is relaxed to `0 ≤ z ∧ z ≤ 1`, the
indicator constraints admit `(a, hHat, hCheck, z) = (0, 1, 1, 1 / 2)` with `hHat ≠ Real.relu a`. -/
theorem exists_fractional_not_eq_relu :
    ∃ a hHat hCheck z : ℝ,
      a = hHat - hCheck ∧ (z = 1 → hHat ≤ 0) ∧ (z = 0 → hCheck ≤ 0) ∧
        0 ≤ hHat ∧ 0 ≤ hCheck ∧ (0 ≤ z ∧ z ≤ 1) ∧ hHat ≠ Real.relu a := by
  refine ⟨0, 1, 1, 1 / 2, by norm_num, fun h ↦ by norm_num at h, fun h ↦ by norm_num at h,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [Real.relu_zero]; exact one_ne_zero

namespace ReluMLPParams

variable {d₀ ℓ : ℕ} {d : Fin (ℓ + 1) → ℕ}

/-- Layerwise Fischetti–Jo indicator-constraint feasibility across all `ℓ + 1` hidden layers of a
scalar-output ReLU network `θ : ReluMLPParams d₀ ℓ d` on input `α`. -/
def IsIndicatorFeasible (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ)
    (hHat hCheck z : (m : Fin (ℓ + 1)) → Fin (d m) → ℝ) : Prop :=
  (∀ j : Fin (d 0),
    IsReluIndicatorNeuron ((θ.inputWeight *ᵥ α + θ.inputBias) j)
      (hHat 0 j) (hCheck 0 j) (z 0 j)) ∧
  ∀ (m : Fin ℓ) (j : Fin (d m.succ)),
    IsReluIndicatorNeuron ((θ.hiddenWeight m *ᵥ hHat m.castSucc + θ.hiddenBias m) j)
      (hHat m.succ j) (hCheck m.succ j) (z m.succ j)

theorem isIndicatorFeasible_def (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ)
    (hHat hCheck z : (m : Fin (ℓ + 1)) → Fin (d m) → ℝ) :
    θ.IsIndicatorFeasible α hHat hCheck z =
      ((∀ j : Fin (d 0),
          IsReluIndicatorNeuron ((θ.inputWeight *ᵥ α + θ.inputBias) j)
            (hHat 0 j) (hCheck 0 j) (z 0 j)) ∧
        ∀ (m : Fin ℓ) (j : Fin (d m.succ)),
          IsReluIndicatorNeuron ((θ.hiddenWeight m *ᵥ hHat m.castSucc + θ.hiddenBias m) j)
            (hHat m.succ j) (hCheck m.succ j) (z m.succ j)) := rfl

@[simp, grind =]
theorem isIndicatorFeasible_iff {θ : ReluMLPParams d₀ ℓ d} {α : Fin d₀ → ℝ}
    {hHat hCheck z : (m : Fin (ℓ + 1)) → Fin (d m) → ℝ} :
    θ.IsIndicatorFeasible α hHat hCheck z ↔
      (∀ j : Fin (d 0),
        IsReluIndicatorNeuron ((θ.inputWeight *ᵥ α + θ.inputBias) j)
          (hHat 0 j) (hCheck 0 j) (z 0 j)) ∧
      ∀ (m : Fin ℓ) (j : Fin (d m.succ)),
        IsReluIndicatorNeuron ((θ.hiddenWeight m *ᵥ hHat m.castSucc + θ.hiddenBias m) j)
          (hHat m.succ j) (hCheck m.succ j) (z m.succ j) := Iff.rfl

/-- Multi-layer soundness: every indicator-feasible tuple `(hHat, hCheck, z)` reproduces the exact
hidden-layer activations `hHat = θ.evalHidden α`. -/
theorem evalHidden_eq_of_isIndicatorFeasible {θ : ReluMLPParams d₀ ℓ d} {α : Fin d₀ → ℝ}
    {hHat hCheck z : (m : Fin (ℓ + 1)) → Fin (d m) → ℝ}
    (hfeas : θ.IsIndicatorFeasible α hHat hCheck z) (m : Fin (ℓ + 1)) :
    hHat m = θ.evalHidden α m := by
  induction m using Fin.induction with
  | zero => ext j; exact (hfeas.1 j).eq_relu
  | succ m ih => ext j; have hj := (hfeas.2 m j).eq_relu; rwa [ih] at hj

/-- Multi-layer slack soundness: every indicator-feasible tuple satisfies
`hCheck m j = Real.relu (-(θ.preAct α m j))`. -/
theorem slack_eq_of_isIndicatorFeasible {θ : ReluMLPParams d₀ ℓ d} {α : Fin d₀ → ℝ}
    {hHat hCheck z : (m : Fin (ℓ + 1)) → Fin (d m) → ℝ}
    (hfeas : θ.IsIndicatorFeasible α hHat hCheck z) (m : Fin (ℓ + 1)) (j : Fin (d m)) :
    hCheck m j = Real.relu (-(θ.preAct α m j)) := by
  cases m using Fin.cases with
  | zero => simpa only [preAct_zero] using (hfeas.1 j).slack_eq_relu_neg
  | succ m =>
    have hj := (hfeas.2 m j).slack_eq_relu_neg
    rw [evalHidden_eq_of_isIndicatorFeasible hfeas m.castSucc] at hj
    simpa only [preAct_succ] using hj

/-- Multi-layer completeness: for every network `θ` and input `α`, there exist slack variables
`hCheck` and binary indicators `z` satisfying
`θ.IsIndicatorFeasible α (θ.evalHidden α) hCheck z`. -/
theorem exists_isIndicatorFeasible (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ) :
    ∃ hCheck z, θ.IsIndicatorFeasible α (θ.evalHidden α) hCheck z := by
  have hz : ∀ (m : Fin (ℓ + 1)) (j : Fin (d m)),
      ∃ z, IsReluIndicatorNeuron (θ.preAct α m j)
        (Real.relu (θ.preAct α m j)) (Real.relu (-(θ.preAct α m j))) z :=
    fun m j ↦ exists_isReluIndicatorNeuron (θ.preAct α m j)
  choose z hz using hz
  refine ⟨fun m j ↦ Real.relu (-(θ.preAct α m j)), z, fun j ↦ ?_, fun m j ↦ ?_⟩
  · have h0 := hz 0 j; rwa [← θ.evalHidden_eq_relu_preAct α 0 j, preAct_zero] at h0
  · have hm := hz m.succ j; rwa [← θ.evalHidden_eq_relu_preAct α m.succ j, preAct_succ] at hm

/-- Exact projection equivalence for multi-layer indicator feasibility. -/
theorem exists_isIndicatorFeasible_iff (θ : ReluMLPParams d₀ ℓ d) (α : Fin d₀ → ℝ)
    (hHat : (m : Fin (ℓ + 1)) → Fin (d m) → ℝ) :
    (∃ hCheck z, θ.IsIndicatorFeasible α hHat hCheck z) ↔ hHat = θ.evalHidden α :=
  ⟨fun ⟨_, _, hfeas⟩ ↦ funext (evalHidden_eq_of_isIndicatorFeasible hfeas),
    fun hh ↦ hh ▸ θ.exists_isIndicatorFeasible α⟩

end ReluMLPParams

end IndicatorEncoding

/-! ### 3. Big-$M$ Translation and Pre-Activation Bound Sharpness -/

section BigMEncoding

/-- Single-neuron Fischetti–Jo Big-$M$ MILP encoding of `hHat = max(0, a)` with upper bound
`MPlus` on `a` (activated at `z = 0`) and magnitude bound `MMinus` on `-a` (activated at `z = 1`):
`a = hHat - hCheck`, `hHat ≤ MPlus * (1 - z)`, `hCheck ≤ MMinus * z`, `0 ≤ hHat`, `0 ≤ hCheck`,
and `IsBinary z`. -/
def IsFischettiJoBigMNeuron (MMinus MPlus a hHat hCheck z : ℝ) : Prop :=
  a = hHat - hCheck ∧ hHat ≤ MPlus * (1 - z) ∧ hCheck ≤ MMinus * z ∧
    0 ≤ hHat ∧ 0 ≤ hCheck ∧ IsBinary z

theorem isFischettiJoBigMNeuron_def (MMinus MPlus a hHat hCheck z : ℝ) :
    IsFischettiJoBigMNeuron MMinus MPlus a hHat hCheck z =
      (a = hHat - hCheck ∧ hHat ≤ MPlus * (1 - z) ∧ hCheck ≤ MMinus * z ∧
        0 ≤ hHat ∧ 0 ≤ hCheck ∧ IsBinary z) := rfl

@[simp, grind =]
theorem isFischettiJoBigMNeuron_iff {MMinus MPlus a hHat hCheck z : ℝ} :
    IsFischettiJoBigMNeuron MMinus MPlus a hHat hCheck z ↔
      a = hHat - hCheck ∧ hHat ≤ MPlus * (1 - z) ∧ hCheck ≤ MMinus * z ∧
        0 ≤ hHat ∧ 0 ≤ hCheck ∧ IsBinary z := Iff.rfl

/-- Complemented-binary equivalence between `IsFischettiJoBigMNeuron` and
`Optimization.IsReluBigMNeuron (-MMinus) MPlus` under `z ↔ 1 - z`. -/
theorem isFischettiJoBigMNeuron_iff_isReluBigMNeuron {MMinus MPlus a hHat hCheck z : ℝ} :
    IsFischettiJoBigMNeuron MMinus MPlus a hHat hCheck z ↔
      IsReluBigMNeuron (-MMinus) MPlus a hHat hCheck (1 - z) := by
  rw [isFischettiJoBigMNeuron_iff, isReluBigMNeuron_iff, isBinary_iff]
  have hs : (- -MMinus * (1 - (1 - z))) = MMinus * z := by ring
  have hb : (1 - z = 0 ∨ 1 - z = 1) ↔ (z = 0 ∨ z = 1) :=
    ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h0 ↦ Or.inl (by linarith)),
      fun h ↦ h.elim (fun h0 ↦ Or.inr (by linarith)) (fun h1 ↦ Or.inl (by linarith))⟩
  rw [hs, hb]
  exact ⟨fun ⟨ha, hhM, hsM, hh0, hs0, hz⟩ ↦ ⟨ha.symm, hh0, hhM, hs0, hsM, hz⟩,
    fun ⟨ha, hh0, hhM, hs0, hsM, hz⟩ ↦ ⟨ha.symm, hhM, hsM, hh0, hs0, hz⟩⟩

/-- Equivalence of `IsFischettiJoBigMNeuron` with `Optimization.BigMUpper` on `z` and `1 - z`. -/
theorem isFischettiJoBigMNeuron_iff_bigMUpper {MMinus MPlus a hHat hCheck z : ℝ} :
    IsFischettiJoBigMNeuron MMinus MPlus a hHat hCheck z ↔
      a = hHat - hCheck ∧ BigMUpper hHat 0 MPlus z ∧ BigMUpper hCheck 0 MMinus (1 - z) ∧
        0 ≤ hHat ∧ 0 ≤ hCheck ∧ IsBinary z := by
  simp only [isFischettiJoBigMNeuron_iff, bigMUpper_iff]
  have h1 : (hHat - MPlus * (1 - z) ≤ 0) ↔ (hHat ≤ MPlus * (1 - z)) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h2 : (hCheck - MMinus * (1 - (1 - z)) ≤ 0) ↔ (hCheck ≤ MMinus * z) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, h2]

/-- Unconditional soundness of the Big-$M$ translation: for arbitrary constants `MMinus, MPlus : ℝ`,
every Big-$M$-feasible tuple satisfies the indicator constraints `IsReluIndicatorNeuron`. -/
theorem IsFischettiJoBigMNeuron.isReluIndicatorNeuron {MMinus MPlus a hHat hCheck z : ℝ}
    (h : IsFischettiJoBigMNeuron MMinus MPlus a hHat hCheck z) :
    IsReluIndicatorNeuron a hHat hCheck z := by
  obtain ⟨ha, hhM, hsM, hh0, hs0, hz⟩ := isFischettiJoBigMNeuron_iff.mp h
  exact ⟨ha, fun hz1 ↦ by simpa [hz1] using hhM, fun hz0 ↦ by simpa [hz0] using hsM, hh0, hs0, hz⟩

/-- Every feasible `IsFischettiJoBigMNeuron` tuple satisfies `hHat = Real.relu a`, unconditionally
in `MMinus` and `MPlus`. -/
theorem IsFischettiJoBigMNeuron.eq_relu {MMinus MPlus a hHat hCheck z : ℝ}
    (h : IsFischettiJoBigMNeuron MMinus MPlus a hHat hCheck z) : hHat = Real.relu a :=
  h.isReluIndicatorNeuron.eq_relu

/-- Every feasible `IsFischettiJoBigMNeuron` tuple satisfies `hCheck = Real.relu (-a)`,
unconditionally in `MMinus` and `MPlus`. -/
theorem IsFischettiJoBigMNeuron.slack_eq_relu_neg {MMinus MPlus a hHat hCheck z : ℝ}
    (h : IsFischettiJoBigMNeuron MMinus MPlus a hHat hCheck z) : hCheck = Real.relu (-a) :=
  h.isReluIndicatorNeuron.slack_eq_relu_neg

/-- Under valid pre-activation bounds `-MMinus ≤ a` and `a ≤ MPlus`, the Big-$M$ system
`IsFischettiJoBigMNeuron` is equivalent tuple-by-tuple to `IsReluIndicatorNeuron`. -/
theorem isFischettiJoBigMNeuron_iff_isReluIndicatorNeuron_of_bounds
    {MMinus MPlus a hHat hCheck z : ℝ} (hLow : -MMinus ≤ a) (hUp : a ≤ MPlus) :
    IsFischettiJoBigMNeuron MMinus MPlus a hHat hCheck z ↔
      IsReluIndicatorNeuron a hHat hCheck z := by
  refine ⟨IsFischettiJoBigMNeuron.isReluIndicatorNeuron, fun h ↦ ?_⟩
  obtain ⟨ha, hz1, hz0, hh0, hs0, hbin⟩ := isReluIndicatorNeuron_iff_eq_zero.mp h
  refine ⟨ha, ?_, ?_, hh0, hs0, hbin⟩
  · rcases (isBinary_iff z).mp hbin with rfl | rfl
    · linarith [hz0 rfl]
    · simp [hz1 rfl]
  · rcases (isBinary_iff z).mp hbin with rfl | rfl
    · simp [hz0 rfl]
    · linarith [hz1 rfl]

/-- Completeness of the Fischetti–Jo Big-$M$ encoding under valid pre-activation bounds
`-MMinus ≤ a` and `a ≤ MPlus`. -/
theorem exists_isFischettiJoBigMNeuron_of_bounds {MMinus MPlus a : ℝ}
    (hLow : -MMinus ≤ a) (hUp : a ≤ MPlus) :
    ∃ z, IsFischettiJoBigMNeuron MMinus MPlus a (Real.relu a) (Real.relu (-a)) z := by
  obtain ⟨z, hz⟩ := exists_isReluIndicatorNeuron a
  exact ⟨z, (isFischettiJoBigMNeuron_iff_isReluIndicatorNeuron_of_bounds hLow hUp).mpr hz⟩

/-- Infeasibility (spurious cutoff) when `0 ≤ MPlus` and `MPlus < a`. -/
theorem not_exists_isFischettiJoBigMNeuron_of_gt {MMinus MPlus a : ℝ}
    (hMPlus : 0 ≤ MPlus) (hgt : MPlus < a) :
    ¬ ∃ hHat hCheck z, IsFischettiJoBigMNeuron MMinus MPlus a hHat hCheck z := by
  rintro ⟨hHat, hCheck, z, h⟩
  obtain ⟨_, _, hz0, hh_eq⟩ := h.isReluIndicatorNeuron.of_pos (lt_of_le_of_lt hMPlus hgt)
  have hhM := (isFischettiJoBigMNeuron_iff.mp h).2.1
  rw [hz0, hh_eq] at hhM; linarith

/-- Infeasibility (spurious cutoff) when `0 ≤ MMinus` and `a < -MMinus`. -/
theorem not_exists_isFischettiJoBigMNeuron_of_lt {MMinus MPlus a : ℝ}
    (hMMinus : 0 ≤ MMinus) (hlt : a < -MMinus) :
    ¬ ∃ hHat hCheck z, IsFischettiJoBigMNeuron MMinus MPlus a hHat hCheck z := by
  rintro ⟨hHat, hCheck, z, h⟩
  obtain ⟨_, _, hz1, hs_eq⟩ := h.isReluIndicatorNeuron.of_neg (by linarith)
  have hsM := (isFischettiJoBigMNeuron_iff.mp h).2.2.1
  rw [hz1, hs_eq] at hsM; linarith

/-- Sharp feasibility characterization for nonnegative Big-$M$ constants `0 ≤ MMinus` and
`0 ≤ MPlus`: a feasible tuple `(hHat, hCheck, z)` exists iff `-MMinus ≤ a ∧ a ≤ MPlus`. -/
theorem exists_isFischettiJoBigMNeuron_iff_of_nonneg {MMinus MPlus a : ℝ}
    (hMMinus : 0 ≤ MMinus) (hMPlus : 0 ≤ MPlus) :
    (∃ hHat hCheck z, IsFischettiJoBigMNeuron MMinus MPlus a hHat hCheck z) ↔
      -MMinus ≤ a ∧ a ≤ MPlus := by
  refine ⟨fun hex ↦ ⟨?_, ?_⟩, fun ⟨hLow, hUp⟩ ↦
    ⟨Real.relu a, Real.relu (-a), exists_isFischettiJoBigMNeuron_of_bounds hLow hUp⟩⟩
  · by_contra hlt; push Not at hlt; exact not_exists_isFischettiJoBigMNeuron_of_lt hMMinus hlt hex
  · by_contra hgt; push Not at hgt; exact not_exists_isFischettiJoBigMNeuron_of_gt hMPlus hgt hex

end BigMEncoding

/-! ### 4. Non-Degenerate Two-Hidden-Layer Intended-Domain Benchmark -/

section BenchmarkWitness

/-- Concrete two-hidden-layer (`d₀ = 2`, `ℓ = 1`, hidden widths `2` per layer, `H = 4` hidden
units) network witness with mixed-sign weights and both active and inactive ReLU units across both
layers, simultaneously inhabiting `ReluMLPParams`, `reluScalarMLPSpec`,
`ReluMLPParams.IsIndicatorFeasible`, and `IsFischettiJoBigMNeuron`. -/
theorem exists_reluMLPParams_two_layer_witness :
    ∃ (θ : ReluMLPParams 2 1 (fun _ ↦ 2)) (α : Fin 2 → ℝ)
      (hHat hCheck z : (m : Fin 2) → Fin 2 → ℝ),
      totalHiddenUnits (fun _ : Fin 2 ↦ 2) = 4 ∧
      0 < θ.preAct α 0 0 ∧ θ.preAct α 0 1 < 0 ∧
      0 < θ.preAct α 1 0 ∧ θ.preAct α 1 1 < 0 ∧
      θ.IsIndicatorFeasible α hHat hCheck z ∧
      (∀ m j, IsFischettiJoBigMNeuron 10 10 (θ.preAct α m j) (hHat m j) (hCheck m j) (z m j)) ∧
      (reluScalarMLPSpec 2 (fun _ : Fin 2 ↦ 2)).realize θ.toMLPSpecParams α 0 = θ.eval α ∧
      θ.eval α = 7 := by
  let θ : ReluMLPParams 2 1 (fun _ ↦ 2) :=
    { inputWeight := Matrix.of fun j i ↦ if j = 0 then (if i = 0 then 2 else -1) else
        (if i = 0 then -1 else 1)
      inputBias := ![1, -2]
      hiddenWeight := fun _ ↦ Matrix.of fun j i ↦ if j = 0 then (if i = 0 then 1 else 2) else
        (if i = 0 then -1 else 1)
      hiddenBias := fun _ ↦ ![-1, 0]
      outputWeight := ![2, -3]
      outputBias := 1 }
  let α : Fin 2 → ℝ := ![2, 1]
  obtain ⟨hCheck, z, hfeas⟩ := θ.exists_isIndicatorFeasible α
  have hp00 : θ.preAct α 0 0 = 4 := by rw [θ.preAct_zero_apply, Fin.sum_univ_two]; norm_num [θ, α]
  have hp01 : θ.preAct α 0 1 = -3 := by rw [θ.preAct_zero_apply, Fin.sum_univ_two]; norm_num [θ, α]
  have hh00 : θ.evalHidden α 0 0 = 4 := by
    rw [θ.evalHidden_eq_relu_preAct, hp00, Real.relu_def]; norm_num
  have hh01 : θ.evalHidden α 0 1 = 0 := by
    rw [θ.evalHidden_eq_relu_preAct, hp01, Real.relu_def]; norm_num
  have hp10 : θ.preAct α 1 0 = 3 := by
    change θ.preAct α (0 : Fin 1).succ 0 = 3
    rw [θ.preAct_succ_apply, Fin.sum_univ_two]
    change θ.hiddenWeight 0 0 0 * θ.evalHidden α 0 0 +
      θ.hiddenWeight 0 0 1 * θ.evalHidden α 0 1 + θ.hiddenBias 0 0 = 3
    rw [hh00, hh01]; norm_num [θ]
  have hp11 : θ.preAct α 1 1 = -4 := by
    change θ.preAct α (0 : Fin 1).succ 1 = -4
    rw [θ.preAct_succ_apply, Fin.sum_univ_two]
    change θ.hiddenWeight 0 1 0 * θ.evalHidden α 0 0 +
      θ.hiddenWeight 0 1 1 * θ.evalHidden α 0 1 + θ.hiddenBias 0 1 = -4
    rw [hh00, hh01]; norm_num [θ]
  refine ⟨θ, α, θ.evalHidden α, hCheck, z, by simp, by linarith, by linarith,
    by linarith, by linarith, hfeas, ?_, θ.realize_toMLPSpecParams_eq α, ?_⟩
  · intro m j
    have hbd : (-10 : ℝ) ≤ θ.preAct α m j ∧ θ.preAct α m j ≤ 10 := by
      fin_cases m <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, hp00, hp01, hp10, hp11] <;> norm_num
    rw [isFischettiJoBigMNeuron_iff_isReluIndicatorNeuron_of_bounds hbd.1 hbd.2]
    cases m using Fin.cases with
    | zero => simpa only [ReluMLPParams.preAct_zero] using hfeas.1 j
    | succ m => simpa only [ReluMLPParams.preAct_succ] using hfeas.2 m j
  · have hh10 : θ.evalHidden α 1 0 = 3 := by
      rw [θ.evalHidden_eq_relu_preAct, hp10, Real.relu_def]; norm_num
    have hh11 : θ.evalHidden α 1 1 = 0 := by
      rw [θ.evalHidden_eq_relu_preAct, hp11, Real.relu_def]; norm_num
    rw [θ.eval_eq_sum_add, Fin.sum_univ_two]
    change θ.outputWeight 0 * θ.evalHidden α 1 0 +
      θ.outputWeight 1 * θ.evalHidden α 1 1 + θ.outputBias = 7
    rw [hh10, hh11]; norm_num [θ]

end BenchmarkWitness

end Papers.arxiv_2205_12006
