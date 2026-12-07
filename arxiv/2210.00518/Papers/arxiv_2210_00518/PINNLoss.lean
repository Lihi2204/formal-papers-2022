module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat S. Mukhametzhanov, "High Precision
   Differentiation Techniques for Data-Driven Solution of Nonlinear PDEs by Physics-Informed
   Neural Networks", arXiv:2210.00518 (2022-10-02), https://arxiv.org/abs/2210.00518v2. Original
   paper copyright (c) 2022 Marat S. Mukhametzhanov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original author is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Papers.arxiv_2210_00518.Algorithm
public import Papers.arxiv_2210_00518.AlgorithmRemarks

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# PINN Architecture, Surrogate IC, and Derivative / Taylor `PointSetBC` Losses

Formalizes the 5-hidden-layer width-64 PINN architecture (`[2, 64, 64, 64, 64, 64, dOut]`), the
smooth `tanh` neural-network initial-condition surrogate for data-driven unknown `g(x)`, and the
derivative-augmented and Taylor `PointSetBC` PINN loss functionals from Marat S. Mukhametzhanov,
*High Precision Differentiation Techniques for Data-Driven Solution of Nonlinear PDEs by
Physics-Informed Neural Networks* (`arXiv:2210.00518v2`, Section 1, lines 45–47; Section 3,
line 189; and Section 5, lines 362–374).

## Main declarations (`Papers.arxiv_2210_00518.*`)

- **Architecture & realizations**: `IsPaperPINNArch`, `mkPaperPINN`, `zeroPaperPINN`,
  `IsPaperPINNArch.inDim_eq`, `IsPaperPINNArch.outDim_eq`, `IsPaperPINNArch.length_eq`,
  `IsPaperPINNArch.hiddenLength_eq`, `IsPaperPINNArch.paramCount_eq`,
  `IsPaperPINNArch.paramCount_eq_one`, `IsPaperPINNArch.paramCount_eq_two`,
  `exists_isPaperPINNArch`, `exists_not_isPaperPINNArch`, `evalVecPINN`, `evalScalarPINN`,
  `evalVecPINN_zeroPaperPINN`, `evalScalarPINN_zeroPaperPINN`, `contDiff_evalVecPINN`,
  `contDiff_evalScalarPINN`, `evalSurrogateIC`, `evalSurrogateIC_def`, `contDiff_evalSurrogateIC`,
  `repairedAlg1Deriv_evalSurrogateIC`.
- **Derivative & Taylor losses**: `derivLoss`, `derivLoss_nonneg`, `derivLoss_self`,
  `derivLoss_eq_zero_iff`, `derivLoss_eq_paperAlgDeriv`, `derivAugmentedPINNLoss`,
  `derivAugmentedPINNLoss_nonneg`, `derivAugmentedPINNLoss_eq_zero_iff`,
  `isMinOn_derivAugmentedPINNLoss_of_exact`, `taylorPointSetTimes`, `abs_taylorPointSetTimes_le`,
  `taylorPointSetGrid`, `card_taylorPointSetGrid`, `taylorPointSetObs`,
  `taylorPointSetPINNLoss`, `taylorPointSetPINNLoss_nonneg`, `taylorPointSetPINNLoss_eq_zero_iff`,
  `taylorPointSetDataLoss_exact_le`, `isMinOn_pinnLoss_of_exact_pde_bc`.

## Source correspondence

`pde_diff.tex` (`arXiv:2210.00518v2`):
- Section 1 (lines 45–47): derivative-augmented PINN loss $L_d(t, x)$
  (`Papers.arxiv_2210_00518.derivLoss`, `Papers.arxiv_2210_00518.derivAugmentedPINNLoss`).
- Section 3 (line 189): differentiable neural-network surrogate for an unknown initial condition
  `g(x)` (`Papers.arxiv_2210_00518.evalSurrogateIC`,
  `Papers.arxiv_2210_00518.contDiff_evalSurrogateIC`,
  `Papers.arxiv_2210_00518.repairedAlg1Deriv_evalSurrogateIC`).
- Section 5 (lines 362–374): 5-hidden-layer width-64 PINN architecture
  (`Papers.arxiv_2210_00518.IsPaperPINNArch`, `Papers.arxiv_2210_00518.mkPaperPINN`,
  `Papers.arxiv_2210_00518.evalVecPINN`, `Papers.arxiv_2210_00518.evalScalarPINN`) and
  `PointSetBC` Taylor collocation grid at $t = 0.01, 0.02, 0.03, 0.04, 0.05$
  (`Papers.arxiv_2210_00518.taylorPointSetTimes`,
  `Papers.arxiv_2210_00518.taylorPointSetGrid`,
  `Papers.arxiv_2210_00518.taylorPointSetObs`,
  `Papers.arxiv_2210_00518.taylorPointSetPINNLoss`,
  `Papers.arxiv_2210_00518.taylorPointSetDataLoss_exact_le`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_00518

open Set
open scoped ContDiff Nat

/-! ### 1. 5-Hidden-Layer PINN Architecture and Smooth Realizations -/

section Architecture

/-- Paper PINN architecture predicate: 2 inputs, 5 hidden layers of width `64`, `dOut` outputs. -/
def IsPaperPINNArch (dOut : ℕ) (Φ : NeuralNetwork.ANN) : Prop :=
  Φ.dims = [2, 64, 64, 64, 64, 64, dOut]

@[simp, grind =] theorem isPaperPINNArch_iff (dOut : ℕ) (Φ : NeuralNetwork.ANN) :
    IsPaperPINNArch dOut Φ ↔ Φ.dims = [2, 64, 64, 64, 64, 64, dOut] := Iff.rfl

/-- Construct a `[2, 64, 64, 64, 64, 64, dOut]` network from 6 affine layers. -/
@[expose] def mkPaperPINN (dOut : ℕ) (l₁ : NeuralNetwork.AffineLayer 2 64)
    (l₂ l₃ l₄ l₅ : NeuralNetwork.AffineLayer 64 64)
    (l₆ : NeuralNetwork.AffineLayer 64 dOut) : NeuralNetwork.ANN :=
  ⟨2, dOut, .cons l₁ (.cons l₂ (.cons l₃ (.cons l₄ (.cons l₅ (.single l₆)))))⟩

/-- Definitional expansion of `Papers.arxiv_2210_00518.mkPaperPINN`. -/
theorem mkPaperPINN_def (dOut : ℕ) (l₁ : NeuralNetwork.AffineLayer 2 64)
    (l₂ l₃ l₄ l₅ : NeuralNetwork.AffineLayer 64 64) (l₆ : NeuralNetwork.AffineLayer 64 dOut) :
    mkPaperPINN dOut l₁ l₂ l₃ l₄ l₅ l₆ =
      ⟨2, dOut, .cons l₁ (.cons l₂ (.cons l₃ (.cons l₄ (.cons l₅ (.single l₆)))))⟩ := rfl

@[simp, grind =] theorem dims_mkPaperPINN (dOut : ℕ) (l₁ : NeuralNetwork.AffineLayer 2 64)
    (l₂ l₃ l₄ l₅ : NeuralNetwork.AffineLayer 64 64) (l₆ : NeuralNetwork.AffineLayer 64 dOut) :
    (mkPaperPINN dOut l₁ l₂ l₃ l₄ l₅ l₆).dims = [2, 64, 64, 64, 64, 64, dOut] := by
  rw [mkPaperPINN_def, NeuralNetwork.ANN.dims_mk]
  simp only [NeuralNetwork.ANNChain.dims_cons, NeuralNetwork.ANNChain.dims_single]

/-- Any network constructed by `mkPaperPINN` satisfies `IsPaperPINNArch`. -/
theorem isPaperPINNArch_mkPaperPINN (dOut : ℕ) (l₁ : NeuralNetwork.AffineLayer 2 64)
    (l₂ l₃ l₄ l₅ : NeuralNetwork.AffineLayer 64 64) (l₆ : NeuralNetwork.AffineLayer 64 dOut) :
    IsPaperPINNArch dOut (mkPaperPINN dOut l₁ l₂ l₃ l₄ l₅ l₆) :=
  dims_mkPaperPINN dOut l₁ l₂ l₃ l₄ l₅ l₆

/-- Canonical zero-initialized `[2, 64, 64, 64, 64, 64, dOut]` network. -/
@[expose] def zeroPaperPINN (dOut : ℕ) : NeuralNetwork.ANN :=
  mkPaperPINN dOut ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩

/-- Definitional expansion of `Papers.arxiv_2210_00518.zeroPaperPINN`. -/
theorem zeroPaperPINN_def (dOut : ℕ) :
    zeroPaperPINN dOut = mkPaperPINN dOut ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ := rfl

/-- The canonical zero-initialized network `zeroPaperPINN dOut` satisfies `IsPaperPINNArch dOut`. -/
theorem isPaperPINNArch_zeroPaperPINN (dOut : ℕ) :
    IsPaperPINNArch dOut (zeroPaperPINN dOut) := isPaperPINNArch_mkPaperPINN dOut _ _ _ _ _ _

/-- Input dimension of a `[2, 64, 64, 64, 64, 64, dOut]` network is `2`. -/
theorem IsPaperPINNArch.inDim_eq {dOut : ℕ} {Φ : NeuralNetwork.ANN} (h : IsPaperPINNArch dOut Φ) :
    Φ.inDim = 2 :=
  (NeuralNetwork.ANN.inDim_eq_of_dims_eq (h.trans (isPaperPINNArch_zeroPaperPINN dOut).symm)).trans
    rfl

/-- Output dimension of a `[2, 64, 64, 64, 64, 64, dOut]` network is `dOut`. -/
theorem IsPaperPINNArch.outDim_eq {dOut : ℕ} {Φ : NeuralNetwork.ANN} (h : IsPaperPINNArch dOut Φ) :
    Φ.outDim = dOut :=
  (NeuralNetwork.ANN.outDim_eq_of_dims_eq (h.trans (isPaperPINNArch_zeroPaperPINN dOut).symm)).trans
    rfl

/-- Layer count of a `[2, 64, 64, 64, 64, 64, dOut]` network is `6`. -/
theorem IsPaperPINNArch.length_eq {dOut : ℕ} {Φ : NeuralNetwork.ANN} (h : IsPaperPINNArch dOut Φ) :
    Φ.length = 6 :=
  (NeuralNetwork.ANN.length_eq_of_dims_eq (h.trans (isPaperPINNArch_zeroPaperPINN dOut).symm)).trans
    rfl

/-- Hidden-layer count of a `[2, 64, 64, 64, 64, 64, dOut]` network is `5`. -/
theorem IsPaperPINNArch.hiddenLength_eq {dOut : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsPaperPINNArch dOut Φ) : Φ.hiddenLength = 5 := by
  rw [NeuralNetwork.ANN.hiddenLength_def, h.length_eq]

/-- Total parameter count of any `[2, 64, 64, 64, 64, 64, dOut]` network is `16832 + 65 * dOut`. -/
theorem IsPaperPINNArch.paramCount_eq {dOut : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsPaperPINNArch dOut Φ) : Φ.paramCount = 16832 + 65 * dOut := by
  rw [NeuralNetwork.ANN.paramCount_eq_of_dims_eq
      (h.trans (isPaperPINNArch_zeroPaperPINN dOut).symm),
    zeroPaperPINN_def, mkPaperPINN_def, NeuralNetwork.ANN.paramCount_mk]
  simp only [NeuralNetwork.ANNChain.paramCount_cons, NeuralNetwork.ANNChain.paramCount_single]; ring

/-- Total parameter count for scalar output (`dOut = 1`) is `16897`. -/
theorem IsPaperPINNArch.paramCount_eq_one {Φ : NeuralNetwork.ANN} (h : IsPaperPINNArch 1 Φ) :
    Φ.paramCount = 16897 := by rw [h.paramCount_eq]

/-- Total parameter count for two-component output (`dOut = 2`) is `16962`. -/
theorem IsPaperPINNArch.paramCount_eq_two {Φ : NeuralNetwork.ANN} (h : IsPaperPINNArch 2 Φ) :
    Φ.paramCount = 16962 := by rw [h.paramCount_eq]

/-- Non-vacuity witness for `IsPaperPINNArch`. -/
theorem exists_isPaperPINNArch (dOut : ℕ) :
    ∃ Φ : NeuralNetwork.ANN, IsPaperPINNArch dOut Φ ∧ Φ.inDim = 2 ∧ Φ.outDim = dOut ∧
      Φ.hiddenLength = 5 ∧ (0 < dOut → Φ.HasPosDims) := by
  refine ⟨zeroPaperPINN dOut, isPaperPINNArch_zeroPaperPINN dOut, rfl, rfl, rfl, fun hd ↦ ?_⟩
  rw [zeroPaperPINN_def, mkPaperPINN_def, NeuralNetwork.ANN.hasPosDims_mk]; simp [hd]

/-- Negative witness: a single-layer network fails `IsPaperPINNArch`. -/
theorem exists_not_isPaperPINNArch (dOut : ℕ) : ∃ Φ : NeuralNetwork.ANN, ¬ IsPaperPINNArch dOut Φ :=
  ⟨NeuralNetwork.ANN.single (⟨0, 0⟩ : NeuralNetwork.AffineLayer 2 dOut), fun h ↦ by
    have hlen := congrArg List.length (h.symm.trans (NeuralNetwork.ANN.dims_single _))
    norm_num at hlen⟩

/-- Vector realization of a `tanh`-activated PINN on space-time points `p = (t, x)`. -/
@[expose] noncomputable def evalVecPINN (dOut : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2) (hout : Φ.outDim = dOut) (p : ℝ × ℝ) : Fin dOut → ℝ :=
  Φ.realizeAt Real.tanh hin hout (fun i ↦ if i = 0 then p.1 else p.2)

/-- Definitional expansion of `Papers.arxiv_2210_00518.evalVecPINN`. -/
theorem evalVecPINN_def (dOut : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2) (hout : Φ.outDim = dOut) (p : ℝ × ℝ) : evalVecPINN dOut Φ hin hout p =
      Φ.realizeAt Real.tanh hin hout (fun i ↦ if i = 0 then p.1 else p.2) := rfl

/-- Scalar realization of a `tanh`-activated PINN on space-time points `p = (t, x)`. -/
@[expose] noncomputable def evalScalarPINN (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2) (hout : Φ.outDim = 1) (p : ℝ × ℝ) : ℝ := evalVecPINN 1 Φ hin hout p 0

/-- Definitional expansion of `Papers.arxiv_2210_00518.evalScalarPINN`. -/
theorem evalScalarPINN_def (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 1)
    (p : ℝ × ℝ) : evalScalarPINN Φ hin hout p = evalVecPINN 1 Φ hin hout p 0 := rfl

/-- The vector realization of the zero-initialized paper PINN vanishes identically. -/
@[simp] theorem evalVecPINN_zeroPaperPINN (dOut : ℕ)
    (hin : (zeroPaperPINN dOut).inDim = 2) (hout : (zeroPaperPINN dOut).outDim = dOut) :
    evalVecPINN dOut (zeroPaperPINN dOut) hin hout = 0 := by
  have hcongr : ∀ {Φ₁ Φ₂ : NeuralNetwork.ANN}, Φ₁ = Φ₂ →
      ∀ (h1 : Φ₁.inDim = 2) (h2 : Φ₁.outDim = dOut)
        (h1' : Φ₂.inDim = 2) (h2' : Φ₂.outDim = dOut),
        evalVecPINN dOut Φ₁ h1 h2 = evalVecPINN dOut Φ₂ h1' h2' := by
    rintro Φ _ rfl _ _ _ _; rfl
  rw [hcongr ((zeroPaperPINN_def dOut).trans (mkPaperPINN_def dOut _ _ _ _ _ _)) hin hout rfl rfl]
  ext p j
  rw [evalVecPINN_def, NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk]
  have hzero_layer : ∀ {m n : ℕ} (x : Fin m → ℝ),
      (⟨0, 0⟩ : NeuralNetwork.AffineLayer m n).eval x = 0 := fun x ↦ by
    rw [NeuralNetwork.AffineLayer.eval_def, Matrix.zero_mulVec, zero_add]
  have hact_zero : ∀ {d : ℕ}, NeuralNetwork.multidimAct Real.tanh (0 : Fin d → ℝ) = 0 := by
    intro d; ext i
    rw [NeuralNetwork.multidimAct_apply, Pi.zero_apply, Real.tanh_zero]
  simp only [NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    hzero_layer, hact_zero, Pi.zero_apply]

/-- The scalar realization of the zero-initialized paper PINN vanishes identically. -/
@[simp] theorem evalScalarPINN_zeroPaperPINN
    (hin : (zeroPaperPINN 1).inDim = 2) (hout : (zeroPaperPINN 1).outDim = 1) :
    evalScalarPINN (zeroPaperPINN 1) hin hout = 0 := by
  ext p
  rw [evalScalarPINN_def, evalVecPINN_zeroPaperPINN]
  rfl

/-- Every `tanh`-activated vector PINN realization `evalVecPINN` is `ContDiff ℝ ⊤`. -/
theorem contDiff_evalVecPINN (dOut : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2) (hout : Φ.outDim = dOut) : ContDiff ℝ ⊤ (evalVecPINN dOut Φ hin hout) := by
  have hinp : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ fun i : Fin 2 ↦ if i = 0 then p.1 else p.2) :=
    contDiff_pi.mpr fun i ↦ by fin_cases i <;> [simpa using contDiff_fst; simpa using contDiff_snd]
  have hreal : ContDiff ℝ ⊤ (Φ.realizeAt Real.tanh hin hout) :=
    Φ.contDiff_realizeAt NeuralNetwork.contDiff_tanh hin hout
  rw [show evalVecPINN dOut Φ hin hout = fun p ↦ Φ.realizeAt Real.tanh hin hout
      (fun i ↦ if i = 0 then p.1 else p.2) from funext fun p ↦ evalVecPINN_def _ _ _ _ p]
  exact hreal.comp hinp

/-- Every `tanh`-activated scalar PINN realization `evalScalarPINN` is `ContDiff ℝ ⊤`. -/
theorem contDiff_evalScalarPINN (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2) (hout : Φ.outDim = 1) : ContDiff ℝ ⊤ (evalScalarPINN Φ hin hout) := by
  rw [show evalScalarPINN Φ hin hout = fun p ↦ evalVecPINN 1 Φ hin hout p 0 from
    funext fun p ↦ evalScalarPINN_def Φ hin hout p]
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp (contDiff_evalVecPINN 1 Φ hin hout)

/-- Differentiable `tanh`-activated neural-network surrogate for an unknown initial condition
`g(x)` in data-driven PDE solution (`pde_diff.tex`, Section 3, line 189). -/
@[expose] noncomputable def evalSurrogateIC (M : ℕ) (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1)
    (hout : Φ.outDim = M) (x : ℝ) : Fin M → ℝ :=
  Φ.realizeAt Real.tanh hin hout (fun _ ↦ x)

/-- Definitional expansion of `Papers.arxiv_2210_00518.evalSurrogateIC`. -/
theorem evalSurrogateIC_def (M : ℕ) (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1)
    (hout : Φ.outDim = M) (x : ℝ) :
    evalSurrogateIC M Φ hin hout x = Φ.realizeAt Real.tanh hin hout (fun _ ↦ x) := rfl

/-- Every `tanh`-activated surrogate initial-condition network `evalSurrogateIC` is
`ContDiff ℝ ⊤`, so all spatial derivatives required by Algorithm 1 exist smoothly. -/
theorem contDiff_evalSurrogateIC (M : ℕ) (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1)
    (hout : Φ.outDim = M) : ContDiff ℝ ⊤ (evalSurrogateIC M Φ hin hout) := by
  have hinp : ContDiff ℝ ⊤ (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) :=
    contDiff_pi.mpr fun _ ↦ contDiff_id
  have hreal : ContDiff ℝ ⊤ (Φ.realizeAt Real.tanh hin hout) :=
    Φ.contDiff_realizeAt NeuralNetwork.contDiff_tanh hin hout
  rw [show evalSurrogateIC M Φ hin hout = fun x ↦ Φ.realizeAt Real.tanh hin hout (fun _ ↦ x)
      from funext fun x ↦ evalSurrogateIC_def M Φ hin hout x]
  exact hreal.comp hinp

/-- With a `tanh` neural-network surrogate `evalSurrogateIC M Φ hin hout` for the initial
condition, stateful `repairedAlg1Deriv` agrees with `paperAlgDeriv` at every order `i`. -/
theorem repairedAlg1Deriv_evalSurrogateIC {M : ℕ}
    (F : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ) → ℝ → ℝ → Fin M → ℝ)
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = M) (K i : ℕ) :
    repairedAlg1Deriv F (evalSurrogateIC M Φ hin hout) K i =
      paperAlgDeriv F (evalSurrogateIC M Φ hin hout) K i :=
  repairedAlg1Deriv_eq_paperAlgDeriv F (evalSurrogateIC M Φ hin hout) K
    ((contDiff_evalSurrogateIC M Φ hin hout).of_le le_top) i

end Architecture

/-! ### 2. Derivative-Augmented and Taylor `PointSetBC` PINN Losses -/

section Losses

section DerivLoss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] (n : ℕ) (t₀ : ℝ) (pts_x : ι → ℝ)

/-- Sum of MSEs of time derivatives `∂_t^i V(t₀, x_j) - ∂_t^i U(t₀, x_j)` for `1 ≤ i ≤ n`. -/
@[expose] noncomputable def derivLoss (U V : ℝ × ℝ → E) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, NeuralNetwork.dataLoss (fun j ↦ (t₀, pts_x j))
    (fun j ↦ TaylorJet.partialTimeDeriv i U (t₀, pts_x j)) (TaylorJet.partialTimeDeriv i V)

/-- Definitional expansion of `Papers.arxiv_2210_00518.derivLoss`. -/
theorem derivLoss_def (U V : ℝ × ℝ → E) : derivLoss n t₀ pts_x U V =
    ∑ i ∈ Finset.Icc 1 n, NeuralNetwork.dataLoss (fun j ↦ (t₀, pts_x j))
      (fun j ↦ TaylorJet.partialTimeDeriv i U (t₀, pts_x j)) (TaylorJet.partialTimeDeriv i V) :=
  rfl

/-- `derivLoss` is always nonnegative. -/
theorem derivLoss_nonneg (U V : ℝ × ℝ → E) : 0 ≤ derivLoss n t₀ pts_x U V :=
  Finset.sum_nonneg fun _ _ ↦ NeuralNetwork.dataLoss_nonneg _ _ _

/-- `derivLoss` vanishes when the candidate field equals the reference field. -/
@[simp] theorem derivLoss_self (U : ℝ × ℝ → E) : derivLoss n t₀ pts_x U U = 0 := by
  rw [derivLoss_def]
  exact Finset.sum_eq_zero fun _ _ ↦ NeuralNetwork.dataLoss_eq_zero_of_exact _ _ fun _ ↦ rfl

/-- On a nonempty grid `pts_x`, `derivLoss` vanishes iff all `1 ≤ i ≤ n` time derivatives agree. -/
theorem derivLoss_eq_zero_iff [Nonempty ι] (U V : ℝ × ℝ → E) :
    derivLoss n t₀ pts_x U V = 0 ↔ ∀ i ∈ Finset.Icc 1 n, ∀ j : ι,
      TaylorJet.partialTimeDeriv i V (t₀, pts_x j) =
        TaylorJet.partialTimeDeriv i U (t₀, pts_x j) := by
  rw [derivLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ NeuralNetwork.dataLoss_nonneg _ _ _]
  exact ⟨fun h i hi ↦ (NeuralNetwork.dataLoss_eq_zero_iff _ _ _).mp (h i hi),
    fun h i hi ↦ (NeuralNetwork.dataLoss_eq_zero_iff _ _ _).mpr (h i hi)⟩

omit n t₀ in
/-- On a smooth PDE solution `U`, `derivLoss` at `t₀ = 0` matches `paperAlgDeriv F g K`. -/
theorem derivLoss_eq_paperAlgDeriv {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {K M n : ℕ} (hnK : n ≤ K)
    {F : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ) → ℝ → ℝ → Fin M → ℝ}
    {g : ℝ → Fin M → ℝ} {D_x : Set ℝ} {U : ℝ × ℝ → Fin M → ℝ}
    (hx : ∀ j, (0, pts_x j) ∈ Ω) (hD : ∀ x, (0, x) ∈ Ω → x ∈ D_x)
    (hsol : IsFirstOrderPDESolutionOn F g 0 D_x Ω U) (hU : ContDiffOn ℝ (K + 2 : ℕ) U Ω)
    (hF : ∀ j, ContDiffAt ℝ K (fun q : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × ℝ × ℝ ↦
        F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (U (0, pts_x j), partialSnd U (0, pts_x j), partialSnd (partialSnd U) (0, pts_x j),
        0, pts_x j))
    (V : ℝ × ℝ → Fin M → ℝ) :
    derivLoss n 0 pts_x U V = ∑ i ∈ Finset.Icc 1 n, NeuralNetwork.dataLoss (fun j ↦ (0, pts_x j))
      (fun j ↦ paperAlgDeriv F g K i (pts_x j)) (TaylorJet.partialTimeDeriv i V) := by
  rw [derivLoss_def]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiK : i ≤ K := (Finset.mem_Icc.mp hi).2.trans hnK
  rw [show (fun j ↦ TaylorJet.partialTimeDeriv i U (0, pts_x j)) =
      fun j ↦ paperAlgDeriv F g K i (pts_x j) from funext fun j ↦ funext fun k ↦ by
    rw [paperAlg_recovers_timeDerivs hΩ (hx j) hD hsol hU (hF j) hiK k,
      TaylorJet.partialTimeDeriv_pi_apply hΩ
        (hU.of_le (by exact_mod_cast (by omega : i ≤ K + 2))) (hx j) k,
      TaylorJet.partialTimeDeriv_def]]

end DerivLoss

section DerivAugmented

variable {Y W B : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup W] [SeminormedAddCommGroup B]
  {ι_p ι_b ι_x : Type*} [Fintype ι_p] [Fintype ι_b] [Fintype ι_x]
  (w_p w_b w_d : ℝ) (D : (ℝ × ℝ → Y) → ℝ × ℝ → W) (f : ℝ × ℝ → W)
  (B_op : (ℝ × ℝ → Y) → ℝ × ℝ → B) (bcTarget : ℝ × ℝ → B)
  (pts_p : ι_p → ℝ × ℝ) (pts_b : ι_b → ℝ × ℝ) (n : ℕ) (t₀ : ℝ) (pts_x : ι_x → ℝ)

/-- Derivative-augmented PINN loss (`pde_diff.tex`, lines 45–47). -/
@[expose] noncomputable def derivAugmentedPINNLoss (U V : ℝ × ℝ → Y) : ℝ :=
  NeuralNetwork.pinnLoss w_p w_b D f B_op bcTarget pts_p pts_b V + w_d * derivLoss n t₀ pts_x U V

/-- Definitional expansion of `Papers.arxiv_2210_00518.derivAugmentedPINNLoss`. -/
theorem derivAugmentedPINNLoss_def (U V : ℝ × ℝ → Y) :
    derivAugmentedPINNLoss w_p w_b w_d D f B_op bcTarget pts_p pts_b n t₀ pts_x U V =
      NeuralNetwork.pinnLoss w_p w_b D f B_op bcTarget pts_p pts_b V +
        w_d * derivLoss n t₀ pts_x U V := rfl

variable {w_p w_b w_d} in
/-- `derivAugmentedPINNLoss` is nonnegative for nonnegative weights. -/
theorem derivAugmentedPINNLoss_nonneg (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwd : 0 ≤ w_d)
    (U V : ℝ × ℝ → Y) :
    0 ≤ derivAugmentedPINNLoss w_p w_b w_d D f B_op bcTarget pts_p pts_b n t₀ pts_x U V :=
  add_nonneg (NeuralNetwork.pinnLoss_nonneg hwp hwb D f B_op bcTarget pts_p pts_b V)
    (mul_nonneg hwd (derivLoss_nonneg n t₀ pts_x U V))

omit [SeminormedAddCommGroup W] [SeminormedAddCommGroup B] in
/-- With positive weights on nonempty grids, `derivAugmentedPINNLoss` vanishes iff the PDE, BC,
and `1 ≤ i ≤ n` time derivatives match at sampled points. -/
theorem derivAugmentedPINNLoss_eq_zero_iff {W' B' : Type*}
    [NormedAddCommGroup W'] [NormedAddCommGroup B'] [Nonempty ι_p] [Nonempty ι_b] [Nonempty ι_x]
    {w_p w_b w_d : ℝ} (hwp : 0 < w_p) (hwb : 0 < w_b) (hwd : 0 < w_d)
    (D' : (ℝ × ℝ → Y) → ℝ × ℝ → W') (f' : ℝ × ℝ → W')
    (B_op' : (ℝ × ℝ → Y) → ℝ × ℝ → B') (bc' : ℝ × ℝ → B') (U V : ℝ × ℝ → Y) :
    derivAugmentedPINNLoss w_p w_b w_d D' f' B_op' bc' pts_p pts_b n t₀ pts_x U V = 0 ↔
      (∀ i, D' V (pts_p i) = f' (pts_p i)) ∧ (∀ j, B_op' V (pts_b j) = bc' (pts_b j)) ∧
      (∀ i ∈ Finset.Icc 1 n, ∀ k : ι_x,
        TaylorJet.partialTimeDeriv i V (t₀, pts_x k) =
          TaylorJet.partialTimeDeriv i U (t₀, pts_x k)) := by
  rw [derivAugmentedPINNLoss_def,
    add_eq_zero_iff_of_nonneg (NeuralNetwork.pinnLoss_nonneg hwp.le hwb.le _ _ _ _ _ _ V)
      (mul_nonneg hwd.le (derivLoss_nonneg n t₀ pts_x U V)),
    mul_eq_zero, or_iff_right hwd.ne', NeuralNetwork.pinnLoss_eq_zero_iff hwp hwb,
    derivLoss_eq_zero_iff, and_assoc]

variable {w_p w_b w_d} in
/-- An exact PDE and boundary solution globally minimizes `derivAugmentedPINNLoss`. -/
theorem isMinOn_derivAugmentedPINNLoss_of_exact (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwd : 0 ≤ w_d)
    {U : ℝ × ℝ → Y} (hp : ∀ i, D U (pts_p i) = f (pts_p i))
    (hb : ∀ j, B_op U (pts_b j) = bcTarget (pts_b j)) :
    IsMinOn (derivAugmentedPINNLoss w_p w_b w_d D f B_op bcTarget pts_p pts_b n t₀ pts_x U)
      Set.univ U := fun V _ ↦ by
  have hU : derivAugmentedPINNLoss w_p w_b w_d D f B_op bcTarget pts_p pts_b n t₀ pts_x U U =
      0 := by
    rw [derivAugmentedPINNLoss_def, NeuralNetwork.pinnLoss_def,
      NeuralNetwork.physicsLoss_eq_zero_of_exact D f pts_p hp,
      NeuralNetwork.boundaryLoss_eq_zero_of_exact B_op bcTarget pts_b hb, derivLoss_self]; ring
  rw [hU]
  exact derivAugmentedPINNLoss_nonneg D f B_op bcTarget pts_p pts_b n t₀ pts_x hwp hwb hwd U V

end DerivAugmented

/-- The five Taylor collocation times `0.01, 0.02, 0.03, 0.04, 0.05` (`pde_diff.tex`, line 368). -/
@[expose] def taylorPointSetTimes : Fin 5 → ℝ := ![0.01, 0.02, 0.03, 0.04, 0.05]

/-- Definitional expansion of `Papers.arxiv_2210_00518.taylorPointSetTimes`. -/
theorem taylorPointSetTimes_def : taylorPointSetTimes = ![0.01, 0.02, 0.03, 0.04, 0.05] := rfl

/-- Each Taylor collocation time satisfies `|taylorPointSetTimes k| ≤ 0.05`. -/
theorem abs_taylorPointSetTimes_le (k : Fin 5) : |taylorPointSetTimes k| ≤ (0.05 : ℝ) := by
  fin_cases k <;> norm_num [taylorPointSetTimes_def]

/-- Space-time `PointSetBC` collocation grid `(taylorPointSetTimes k, pts_x i)`. -/
@[expose] def taylorPointSetGrid {ι_x : Type*} (pts_x : ι_x → ℝ) : ι_x × Fin 5 → ℝ × ℝ :=
  fun p ↦ (taylorPointSetTimes p.2, pts_x p.1)

/-- Definitional expansion of `Papers.arxiv_2210_00518.taylorPointSetGrid`. -/
theorem taylorPointSetGrid_def {ι_x : Type*} (pts_x : ι_x → ℝ) (p : ι_x × Fin 5) :
    taylorPointSetGrid pts_x p = (taylorPointSetTimes p.2, pts_x p.1) := rfl

/-- When `100` spatial points are chosen, `taylorPointSetGrid` yields `500` space-time points. -/
theorem card_taylorPointSetGrid {ι_x : Type*} [Fintype ι_x] (h : Fintype.card ι_x = 100) :
    Fintype.card (ι_x × Fin 5) = 500 := by rw [Fintype.card_prod, h, Fintype.card_fin]

/-- Taylor `PointSetBC` observation targets evaluated by `paperAlgTaylorEval`. -/
@[expose] noncomputable def taylorPointSetObs {M : ℕ}
    (F : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ) → ℝ → ℝ → Fin M → ℝ)
    (g : ℝ → Fin M → ℝ) (K : ℕ) {ι_x : Type*} (pts_x : ι_x → ℝ) :
    ι_x × Fin 5 → Fin M → ℝ :=
  fun p j ↦ paperAlgTaylorEval F g K (pts_x p.1) j (taylorPointSetTimes p.2)

/-- Definitional expansion of `Papers.arxiv_2210_00518.taylorPointSetObs`. -/
theorem taylorPointSetObs_def {M : ℕ}
    (F : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ) → ℝ → ℝ → Fin M → ℝ)
    (g : ℝ → Fin M → ℝ) (K : ℕ) {ι_x : Type*} (pts_x : ι_x → ℝ) (p : ι_x × Fin 5) (j : Fin M) :
    taylorPointSetObs F g K pts_x p j =
      paperAlgTaylorEval F g K (pts_x p.1) j (taylorPointSetTimes p.2) := rfl

section TaylorPointSet

variable {M : ℕ} {W B : Type*} [SeminormedAddCommGroup W] [SeminormedAddCommGroup B]
  {ι_p ι_b ι_x : Type*} [Fintype ι_p] [Fintype ι_b] [Fintype ι_x]
  (w_p w_b w_d : ℝ) (D : (ℝ × ℝ → Fin M → ℝ) → ℝ × ℝ → W) (f : ℝ × ℝ → W)
  (B_op : (ℝ × ℝ → Fin M → ℝ) → ℝ × ℝ → B) (bcTarget : ℝ × ℝ → B)
  (F : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ) → ℝ → ℝ → Fin M → ℝ)
  (g : ℝ → Fin M → ℝ) (K : ℕ) (pts_p : ι_p → ℝ × ℝ) (pts_b : ι_b → ℝ × ℝ) (pts_x : ι_x → ℝ)

/-- PINN loss augmented with `PointSetBC` Taylor expansion data via `NeuralNetwork.pinnDataLoss`. -/
@[expose] noncomputable def taylorPointSetPINNLoss (V : ℝ × ℝ → Fin M → ℝ) : ℝ :=
  NeuralNetwork.pinnDataLoss w_p w_b w_d
    (fun u p ↦ D (fun q ↦ (u q).ofLp) p) f (fun u p ↦ B_op (fun q ↦ (u q).ofLp) p) bcTarget
    pts_p pts_b (taylorPointSetGrid pts_x)
    (fun p ↦ WithLp.toLp 2 (taylorPointSetObs F g K pts_x p)) (fun q ↦ WithLp.toLp 2 (V q))

/-- Definitional expansion of `Papers.arxiv_2210_00518.taylorPointSetPINNLoss`. -/
theorem taylorPointSetPINNLoss_def (V : ℝ × ℝ → Fin M → ℝ) :
    taylorPointSetPINNLoss w_p w_b w_d D f B_op bcTarget F g K pts_p pts_b pts_x V =
      NeuralNetwork.pinnDataLoss w_p w_b w_d
        (fun u p ↦ D (fun q ↦ (u q).ofLp) p) f (fun u p ↦ B_op (fun q ↦ (u q).ofLp) p) bcTarget
        pts_p pts_b (taylorPointSetGrid pts_x)
        (fun p ↦ WithLp.toLp 2 (taylorPointSetObs F g K pts_x p))
        (fun q ↦ WithLp.toLp 2 (V q)) := rfl

variable {w_p w_b w_d} in
/-- `taylorPointSetPINNLoss` is nonnegative whenever all weights are nonnegative. -/
theorem taylorPointSetPINNLoss_nonneg (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwd : 0 ≤ w_d)
    (V : ℝ × ℝ → Fin M → ℝ) :
    0 ≤ taylorPointSetPINNLoss w_p w_b w_d D f B_op bcTarget F g K pts_p pts_b pts_x V :=
  NeuralNetwork.pinnDataLoss_nonneg hwp hwb hwd _ _ _ _ _ _ _ _ _

omit [SeminormedAddCommGroup W] [SeminormedAddCommGroup B] in
/-- On nonempty grids with positive weights, `taylorPointSetPINNLoss` vanishes iff the PDE,
boundary conditions, and Taylor `PointSetBC` data match exactly. -/
theorem taylorPointSetPINNLoss_eq_zero_iff {W' B' : Type*}
    [NormedAddCommGroup W'] [NormedAddCommGroup B'] [Nonempty ι_p] [Nonempty ι_b] [Nonempty ι_x]
    {w_p w_b w_d : ℝ} (hwp : 0 < w_p) (hwb : 0 < w_b) (hwd : 0 < w_d)
    (D' : (ℝ × ℝ → Fin M → ℝ) → ℝ × ℝ → W') (f' : ℝ × ℝ → W')
    (B_op' : (ℝ × ℝ → Fin M → ℝ) → ℝ × ℝ → B') (bc' : ℝ × ℝ → B') (V : ℝ × ℝ → Fin M → ℝ) :
    taylorPointSetPINNLoss w_p w_b w_d D' f' B_op' bc' F g K pts_p pts_b pts_x V = 0 ↔
      (∀ i, D' V (pts_p i) = f' (pts_p i)) ∧ (∀ j, B_op' V (pts_b j) = bc' (pts_b j)) ∧
      (∀ p, V (taylorPointSetGrid pts_x p) = taylorPointSetObs F g K pts_x p) := by
  rw [taylorPointSetPINNLoss_def, NeuralNetwork.pinnDataLoss_eq_zero_iff hwp hwb hwd]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun _ ↦ (WithLp.toLp_injective 2).eq_iff))

end TaylorPointSet

/-- Quantitative Taylor data-loss bound on exact PDE solutions: the Euclidean `PointSetBC` data
loss between a `C^(K+2)` PDE solution `u` and `taylorPointSetObs` is bounded by
`M * (B * 0.05^(K+1) / (K+1)!)^2`. -/
theorem taylorPointSetDataLoss_exact_le {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {K M : ℕ}
    {F : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ) → ℝ → ℝ → Fin M → ℝ}
    {g : ℝ → Fin M → ℝ} {D_x : Set ℝ} {u : ℝ × ℝ → Fin M → ℝ}
    {ι_x : Type*} [Fintype ι_x] (pts_x : ι_x → ℝ) {B : ℝ}
    (hseg : ∀ i k τ, τ ∈ uIcc 0 (taylorPointSetTimes k) → (τ, pts_x i) ∈ Ω)
    (hD : ∀ x, (0, x) ∈ Ω → x ∈ D_x) (hsol : IsFirstOrderPDESolutionOn F g 0 D_x Ω u)
    (hu : ContDiffOn ℝ (K + 2 : ℕ) u Ω)
    (hF : ∀ i, ContDiffAt ℝ K (fun q : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × ℝ × ℝ ↦
        F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (u (0, pts_x i), partialSnd u (0, pts_x i), partialSnd (partialSnd u) (0, pts_x i),
        0, pts_x i))
    (hB : ∀ i k j τ, τ ∈ uIoo 0 (taylorPointSetTimes k) →
      |iteratedDeriv (K + 1) (fun t ↦ u (t, pts_x i) j) τ| ≤ B) :
    NeuralNetwork.dataLoss (taylorPointSetGrid pts_x)
      (fun p ↦ WithLp.toLp 2 (taylorPointSetObs F g K pts_x p)) (fun q ↦ WithLp.toLp 2 (u q)) ≤
        (M : ℝ) * (B * (0.05 : ℝ) ^ (K + 1) / ((K + 1)! : ℝ)) ^ 2 := by
  by_cases hι : IsEmpty ι_x
  · rw [NeuralNetwork.dataLoss_eq_zero_of_isEmpty]; positivity
  · rw [not_isEmpty_iff] at hι
    by_cases hM : M = 0
    · subst hM; rw [NeuralNetwork.dataLoss_def]; simp [EuclideanSpace.real_norm_sq_eq]
    · obtain ⟨i₀⟩ := hι
      have hne : Nonempty (ι_x × Fin 5) := ⟨(i₀, 0)⟩
      have h05 : (0.005 : ℝ) ∈ uIoo 0 (taylorPointSetTimes 0) := by
        rw [uIoo_of_le (by norm_num [taylorPointSetTimes_def])]; norm_num [taylorPointSetTimes_def]
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB i₀ 0 ⟨0, Nat.pos_of_ne_zero hM⟩ 0.005 h05)
      have hterm : ∀ p : ι_x × Fin 5, ∀ j : Fin M,
          (u (taylorPointSetGrid pts_x p) j - taylorPointSetObs F g K pts_x p j) ^ 2 ≤
            (B * (0.05 : ℝ) ^ (K + 1) / ((K + 1)! : ℝ)) ^ 2 := fun p j ↦ by
        have hrem :=
          abs_sub_paperAlgTaylorEval_le hΩ (hseg p.1 p.2) hD hsol hu (hF p.1) (hB p.1 p.2 j)
        have hpow : |taylorPointSetTimes p.2| ^ (K + 1) ≤ (0.05 : ℝ) ^ (K + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_taylorPointSetTimes_le p.2) (K + 1)
        have hle : |u (taylorPointSetGrid pts_x p) j - taylorPointSetObs F g K pts_x p j| ≤
            B * (0.05 : ℝ) ^ (K + 1) / ((K + 1)! : ℝ) := hrem.trans (by gcongr)
        rw [← sq_abs (u (taylorPointSetGrid pts_x p) j - taylorPointSetObs F g K pts_x p j)]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      have hsq : ∑ p : ι_x × Fin 5,
          ‖WithLp.toLp 2 (u (taylorPointSetGrid pts_x p)) -
            WithLp.toLp 2 (taylorPointSetObs F g K pts_x p)‖ ^ 2 =
          ∑ p : ι_x × Fin 5, ∑ j : Fin M,
            (u (taylorPointSetGrid pts_x p) j - taylorPointSetObs F g K pts_x p j) ^ 2 :=
        Finset.sum_congr rfl fun p _ ↦ by rw [EuclideanSpace.real_norm_sq_eq]; simp [PiLp.sub_apply]
      have hsum : ∑ p : ι_x × Fin 5,
          ‖WithLp.toLp 2 (u (taylorPointSetGrid pts_x p)) -
            WithLp.toLp 2 (taylorPointSetObs F g K pts_x p)‖ ^ 2 ≤
          ((M : ℝ) * (B * (0.05 : ℝ) ^ (K + 1) / ((K + 1)! : ℝ)) ^ 2) *
            (Fintype.card (ι_x × Fin 5) : ℝ) := by
        rw [hsq]
        exact (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun j _ ↦ hterm p j).trans_eq (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      rw [NeuralNetwork.dataLoss_def]
      exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr hsum

/-- An exact solution of `D u = f` on `Ω` and `B_op u = bcTarget` on `Γ` globally minimizes
`NeuralNetwork.pinnLoss` on collocation points drawn from `Ω` and `Γ`. -/
theorem isMinOn_pinnLoss_of_exact_pde_bc {X Y W B : Type*}
    [SeminormedAddCommGroup W] [SeminormedAddCommGroup B]
    {ι_p ι_b : Type*} [Fintype ι_p] [Fintype ι_b] {w_p w_b : ℝ} (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b)
    (D : (X → Y) → X → W) (f : X → W) (B_op : (X → Y) → X → B) (bcTarget : X → B)
    (Ω Γ : Set X) (pts_p : ι_p → X) (pts_b : ι_b → X)
    (hΩ : ∀ i, pts_p i ∈ Ω) (hΓ : ∀ j, pts_b j ∈ Γ) {u : X → Y}
    (hpde : ∀ x ∈ Ω, D u x = f x) (hbc : ∀ x ∈ Γ, B_op u x = bcTarget x) :
    IsMinOn (NeuralNetwork.pinnLoss w_p w_b D f B_op bcTarget pts_p pts_b) Set.univ u :=
  NeuralNetwork.isMinOn_pinnLoss_of_exact hwp hwb D f B_op bcTarget pts_p pts_b
    (fun i ↦ hpde _ (hΩ i)) (fun j ↦ hbc _ (hΓ j))

end Losses

end Papers.arxiv_2210_00518
