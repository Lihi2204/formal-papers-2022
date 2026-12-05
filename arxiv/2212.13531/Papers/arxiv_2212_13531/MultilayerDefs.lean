module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.Operations

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gangal, Luis Kim, Sean P. Carney,
   "Physics informed neural networks for elliptic equations with oscillatory differential
   operators", arXiv:2212.13531, https://arxiv.org/abs/2212.13531. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Multilayer Neural Network Architecture on `NeuralNetwork.ANN`

This module formalizes the `Λ`-hidden-layer 1D fully connected neural network parameterization
(`MultiLayerParam`), its representation on `NeuralNetwork.ANNChain` and `NeuralNetwork.ANN`
(`mlHiddenLayer`, `mlOutLayer`, `mlChainFrom`, `mlAnn`, `mlRealize`), recursive hidden-layer
evaluations (`mlHiddenEval`), and `ContDiff` regularity from Arnav Gangal, Luis Kim, and Sean P.
Carney, *Physics informed neural networks for elliptic equations with oscillatory differential
operators*, `arXiv:2212.13531v2` (2023). All results are proved under standard Lean axioms.

## Main declarations

- **Parameter indexing & projections**: `Papers.arxiv_2212_13531.MultiLayerParam`,
  `multiLayerParamEquiv`, `instDecidableEqMultiLayerParam`, `instFintypeMultiLayerParam`,
  `mlWeightParam`, `mlBiasParam`, `mlOutWeightParam`, `mlOutBiasParam`,
  `mlWeight`, `mlBias`, `mlOutWeight`, `mlOutBias`.
- **`NeuralNetwork.ANN` realization & hidden layers**: `mlHiddenLayer`, `mlOutLayer`,
  `mlChainFrom`, `mlAnn`, `mlRealize`, `mlHiddenEval`, `mlAnn_realize_eq`, `mlRealize_eq`.
- **Smoothness**: `contDiff_mlHiddenEval`, `contDiff_mlAnn_realize`, `contDiff_mlRealize`.

## Source correspondence

- `ntk_theory.tex:575–595`: `MultiLayerParam`, `mlAnn`, `mlRealize`,
  `mlHiddenEval`, `mlRealize_eq`.
- `second_thm_proof.tex:1–26`: `mlAnn_realize_eq`, `mlHiddenEval_succ`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13531

/-! ### Multilayer Parameter Space and `NeuralNetwork.ANN` Representation -/

section MultilayerArchitecture

/-- Parameter index type for a `Λ`-hidden-layer 1D neural network with widths `d`. -/
inductive MultiLayerParam (Λ : ℕ) (d : Fin (Λ + 1) → ℕ) : Type
  | weight (l : Fin Λ) (i : Fin (d l.succ)) (j : Fin (d l.castSucc)) : MultiLayerParam Λ d
  | bias (l : Fin Λ) (i : Fin (d l.succ)) : MultiLayerParam Λ d
  | outWeight (γ : Fin (d (Fin.last Λ))) : MultiLayerParam Λ d
  | outBias : MultiLayerParam Λ d

/-- Equivalence between `MultiLayerParam Λ d` and nested finite sigma/sum types. -/
def multiLayerParamEquiv (Λ : ℕ) (d : Fin (Λ + 1) → ℕ) :
    MultiLayerParam Λ d ≃ (((l : Fin Λ) × Fin (d l.succ) × Fin (d l.castSucc)) ⊕
        ((l : Fin Λ) × Fin (d l.succ))) ⊕ (Fin (d (Fin.last Λ)) ⊕ Unit) where
  toFun | .weight l i j => .inl (.inl ⟨l, i, j⟩) | .bias l i => .inl (.inr ⟨l, i⟩)
        | .outWeight γ => .inr (.inl γ) | .outBias => .inr (.inr ())
  invFun | .inl (.inl ⟨l, i, j⟩) => .weight l i j | .inl (.inr ⟨l, i⟩) => .bias l i
         | .inr (.inl γ) => .outWeight γ | .inr (.inr ()) => .outBias
  left_inv p := by cases p <;> rfl
  right_inv x := by rcases x with (⟨_, _, _⟩ | ⟨_, _⟩) | (_ | ⟨⟩) <;> rfl

@[simp, grind =] lemma multiLayerParamEquiv_apply {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (p : MultiLayerParam Λ d) : multiLayerParamEquiv Λ d p = match p with
      | .weight l i j => .inl (.inl ⟨l, i, j⟩) | .bias l i => .inl (.inr ⟨l, i⟩)
      | .outWeight γ => .inr (.inl γ) | .outBias => .inr (.inr ()) := by cases p <;> rfl

@[simp, grind =] lemma multiLayerParamEquiv_symm_apply {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (x : (((l : Fin Λ) × Fin (d l.succ) × Fin (d l.castSucc)) ⊕
        ((l : Fin Λ) × Fin (d l.succ))) ⊕ (Fin (d (Fin.last Λ)) ⊕ Unit)) :
    (multiLayerParamEquiv Λ d).symm x = match x with
      | .inl (.inl ⟨l, i, j⟩) => .weight l i j | .inl (.inr ⟨l, i⟩) => .bias l i
      | .inr (.inl γ) => .outWeight γ | .inr (.inr ()) => .outBias := by
  rcases x with (⟨_, _, _⟩ | ⟨_, _⟩) | (_ | ⟨⟩) <;> rfl

/-- Decidable equality on `MultiLayerParam Λ d` via `multiLayerParamEquiv`. -/
instance instDecidableEqMultiLayerParam (Λ : ℕ) (d : Fin (Λ + 1) → ℕ) :
    DecidableEq (MultiLayerParam Λ d) := (multiLayerParamEquiv Λ d).injective.decidableEq

/-- `Fintype` structure on `MultiLayerParam Λ d` via `multiLayerParamEquiv`. -/
instance instFintypeMultiLayerParam (Λ : ℕ) (d : Fin (Λ + 1) → ℕ) :
    Fintype (MultiLayerParam Λ d) := Fintype.ofEquiv _ (multiLayerParamEquiv Λ d).symm

/-- Parameter index for hidden weight `(i, j)` in hidden layer `l + 1`. -/
def mlWeightParam {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (l : Fin Λ) (i : Fin (d l.succ))
    (j : Fin (d l.castSucc)) : MultiLayerParam Λ d := .weight l i j

lemma mlWeightParam_def {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (l : Fin Λ) (i : Fin (d l.succ))
    (j : Fin (d l.castSucc)) : mlWeightParam l i j = MultiLayerParam.weight l i j := rfl

/-- Parameter index for hidden bias `i` in hidden layer `l + 1`. -/
def mlBiasParam {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (l : Fin Λ) (i : Fin (d l.succ)) :
    MultiLayerParam Λ d := .bias l i

lemma mlBiasParam_def {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (l : Fin Λ) (i : Fin (d l.succ)) :
    mlBiasParam l i = MultiLayerParam.bias l i := rfl

/-- Parameter index for readout weight `γ`. -/
def mlOutWeightParam {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (γ : Fin (d (Fin.last Λ))) :
    MultiLayerParam Λ d := .outWeight γ

lemma mlOutWeightParam_def {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (γ : Fin (d (Fin.last Λ))) :
    mlOutWeightParam γ = MultiLayerParam.outWeight γ := rfl

/-- Parameter index for the scalar readout bias. -/
def mlOutBiasParam {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} : MultiLayerParam Λ d := .outBias

lemma mlOutBiasParam_def {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} :
    (mlOutBiasParam : MultiLayerParam Λ d) = .outBias := rfl

/-- Extract hidden weight `(i, j)` in hidden layer `l + 1` from `th`. -/
def mlWeight {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (th : MultiLayerParam Λ d → ℝ)
    (l : Fin Λ) (i : Fin (d l.succ)) (j : Fin (d l.castSucc)) : ℝ := th (.weight l i j)

lemma mlWeight_def {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (th : MultiLayerParam Λ d → ℝ) (l : Fin Λ)
    (i : Fin (d l.succ)) (j : Fin (d l.castSucc)) : mlWeight th l i j = th (.weight l i j) := rfl

/-- Extract hidden bias `i` in hidden layer `l + 1` from `th`. -/
def mlBias {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (th : MultiLayerParam Λ d → ℝ)
    (l : Fin Λ) (i : Fin (d l.succ)) : ℝ := th (.bias l i)

lemma mlBias_def {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (th : MultiLayerParam Λ d → ℝ) (l : Fin Λ)
    (i : Fin (d l.succ)) : mlBias th l i = th (.bias l i) := rfl

/-- Extract readout weight `γ` from `th`. -/
def mlOutWeight {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (th : MultiLayerParam Λ d → ℝ)
    (γ : Fin (d (Fin.last Λ))) : ℝ := th (.outWeight γ)

lemma mlOutWeight_def {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (th : MultiLayerParam Λ d → ℝ)
    (γ : Fin (d (Fin.last Λ))) : mlOutWeight th γ = th (.outWeight γ) := rfl

/-- Extract scalar readout bias from `th`. -/
def mlOutBias {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (th : MultiLayerParam Λ d → ℝ) : ℝ := th .outBias

lemma mlOutBias_def {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (th : MultiLayerParam Λ d → ℝ) :
    mlOutBias th = th .outBias := rfl

@[simp, grind =] lemma mlWeight_update_outWeight {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (th : MultiLayerParam Λ d → ℝ) (γ : Fin (d (Fin.last Λ))) (w : ℝ) (l : Fin Λ)
    (i : Fin (d l.succ)) (j : Fin (d l.castSucc)) :
    mlWeight (Function.update th (mlOutWeightParam γ) w) l i j = mlWeight th l i j :=
  Function.update_of_ne (by rintro ⟨⟩) _ _

@[simp, grind =] lemma mlBias_update_outWeight {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (th : MultiLayerParam Λ d → ℝ) (γ : Fin (d (Fin.last Λ))) (w : ℝ) (l : Fin Λ)
    (i : Fin (d l.succ)) : mlBias (Function.update th (mlOutWeightParam γ) w) l i =
      mlBias th l i := Function.update_of_ne (by rintro ⟨⟩) _ _

@[simp, grind =] lemma mlOutBias_update_outWeight {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (th : MultiLayerParam Λ d → ℝ) (γ : Fin (d (Fin.last Λ))) (w : ℝ) :
    mlOutBias (Function.update th (mlOutWeightParam γ) w) = mlOutBias th :=
  Function.update_of_ne (by rintro ⟨⟩) _ _

@[simp, grind =] lemma mlOutWeight_update_outWeight {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (th : MultiLayerParam Λ d → ℝ) (γ γ' : Fin (d (Fin.last Λ))) (w : ℝ) :
    mlOutWeight (Function.update th (mlOutWeightParam γ) w) γ' =
      if γ' = γ then w else mlOutWeight th γ' := by
  rw [mlOutWeight_def, mlOutWeight_def]; rcases eq_or_ne γ' γ with rfl | hne
  · simp [mlOutWeightParam_def]
  · simp [mlOutWeightParam_def, Function.update_of_ne, hne]

@[simp, grind =] lemma mlWeight_update_outBias {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (th : MultiLayerParam Λ d → ℝ) (w : ℝ) (l : Fin Λ) (i : Fin (d l.succ))
    (j : Fin (d l.castSucc)) :
    mlWeight (Function.update th mlOutBiasParam w) l i j = mlWeight th l i j :=
  Function.update_of_ne (by rintro ⟨⟩) _ _

@[simp, grind =] lemma mlBias_update_outBias {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (th : MultiLayerParam Λ d → ℝ) (w : ℝ) (l : Fin Λ) (i : Fin (d l.succ)) :
    mlBias (Function.update th mlOutBiasParam w) l i = mlBias th l i :=
  Function.update_of_ne (by rintro ⟨⟩) _ _

@[simp, grind =] lemma mlOutWeight_update_outBias {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (th : MultiLayerParam Λ d → ℝ) (w : ℝ) (γ : Fin (d (Fin.last Λ))) :
    mlOutWeight (Function.update th mlOutBiasParam w) γ = mlOutWeight th γ :=
  Function.update_of_ne (by rintro ⟨⟩) _ _

@[simp, grind =] lemma mlOutBias_update_outBias {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (th : MultiLayerParam Λ d → ℝ) (w : ℝ) :
    mlOutBias (Function.update th mlOutBiasParam w) = w := by
  simp [mlOutBias_def, mlOutBiasParam_def]

/-- Hidden affine layer `l + 1` on `NeuralNetwork.AffineLayer`. -/
def mlHiddenLayer {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (l : Fin Λ) (th : MultiLayerParam Λ d → ℝ) :
    NeuralNetwork.AffineLayer (d l.castSucc) (d l.succ) where
  weight := Matrix.of fun i j ↦ mlWeight th l i j
  bias := fun i ↦ mlBias th l i

lemma mlHiddenLayer_def {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (l : Fin Λ) (th : MultiLayerParam Λ d → ℝ) :
    mlHiddenLayer l th = ⟨Matrix.of fun i j ↦ mlWeight th l i j, fun i ↦ mlBias th l i⟩ := rfl

/-- Scalar readout affine layer on `NeuralNetwork.AffineLayer`. -/
def mlOutLayer {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (th : MultiLayerParam Λ d → ℝ) :
    NeuralNetwork.AffineLayer (d (Fin.last Λ)) 1 where
  weight := Matrix.of fun _ γ ↦ mlOutWeight th γ
  bias := fun _ ↦ mlOutBias th

lemma mlOutLayer_def {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (th : MultiLayerParam Λ d → ℝ) :
    mlOutLayer th = ⟨Matrix.of fun _ γ ↦ mlOutWeight th γ, fun _ ↦ mlOutBias th⟩ := rfl

/-- Tail `NeuralNetwork.ANNChain` from hidden layer level `l ≤ Λ` to scalar output `1`. -/
def mlChainFrom {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (th : MultiLayerParam Λ d → ℝ)
    (l : ℕ) (hl : l ≤ Λ) : NeuralNetwork.ANNChain (d ⟨l, Nat.lt_succ_of_le hl⟩) 1 :=
  if hlt : l < Λ then
    NeuralNetwork.ANNChain.cons (mlHiddenLayer ⟨l, hlt⟩ th) (mlChainFrom th (l + 1) hlt)
  else
    have hEq : d (Fin.last Λ) = d ⟨l, Nat.lt_succ_of_le hl⟩ :=
      congrArg d (Fin.ext (by simp only [Fin.val_last]; omega))
    (NeuralNetwork.ANNChain.single (mlOutLayer th)).cast hEq rfl
termination_by Λ - l

lemma mlChainFrom_of_lt {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (th : MultiLayerParam Λ d → ℝ)
    {l : ℕ} (hlt : l < Λ) : mlChainFrom th l (Nat.le_of_lt hlt) =
      NeuralNetwork.ANNChain.cons (mlHiddenLayer ⟨l, hlt⟩ th) (mlChainFrom th (l + 1) hlt) := by
  rw [mlChainFrom]; split_ifs; rfl

lemma mlChainFrom_last {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (th : MultiLayerParam Λ d → ℝ) :
    mlChainFrom th Λ le_rfl = NeuralNetwork.ANNChain.single (mlOutLayer th) := by
  rw [mlChainFrom]; split_ifs with h
  · exact False.elim ((Nat.lt_irrefl Λ) h)
  · exact NeuralNetwork.ANNChain.cast_rfl _

/-- Full `1`-input `1`-output `Λ`-hidden-layer neural network represented on `NeuralNetwork.ANN`. -/
def mlAnn {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (hd0 : d 0 = 1)
    (th : MultiLayerParam Λ d → ℝ) : NeuralNetwork.ANN :=
  ⟨1, 1, (mlChainFrom th 0 (Nat.zero_le Λ)).cast hd0 rfl⟩

@[simp, grind =] lemma inDim_mlAnn {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (hd0 : d 0 = 1)
    (th : MultiLayerParam Λ d → ℝ) : (mlAnn hd0 th).inDim = 1 := rfl

@[simp, grind =] lemma outDim_mlAnn {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (hd0 : d 0 = 1)
    (th : MultiLayerParam Λ d → ℝ) : (mlAnn hd0 th).outDim = 1 := rfl

/-- `inDim` of `mlAnn hd0 th` is `1 ≠ 0`. -/
instance instNeZeroInDimMlAnn {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (hd0 : d 0 = 1)
    (th : MultiLayerParam Λ d → ℝ) : NeZero (mlAnn hd0 th).inDim := ⟨Nat.one_ne_zero⟩

/-- `outDim` of `mlAnn hd0 th` is `1 ≠ 0`. -/
instance instNeZeroOutDimMlAnn {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (hd0 : d 0 = 1)
    (th : MultiLayerParam Λ d → ℝ) : NeZero (mlAnn hd0 th).outDim := ⟨Nat.one_ne_zero⟩

/-- Scalar realization `ℝ → ℝ` of `mlAnn hd0 th` with activation `sigma`. -/
def mlRealize {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (sigma : ℝ → ℝ) (hd0 : d 0 = 1)
    (th : MultiLayerParam Λ d → ℝ) (x : ℝ) : ℝ := (mlAnn hd0 th).realize sigma (fun _ ↦ x) 0

lemma mlRealize_def {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (sigma : ℝ → ℝ) (hd0 : d 0 = 1)
    (th : MultiLayerParam Λ d → ℝ) (x : ℝ) :
    mlRealize sigma hd0 th x = (mlAnn hd0 th).realize sigma (fun _ ↦ x) 0 := rfl

/-- Forward recursive hidden-layer evaluation `u^{(l)}(x)` for `0 ≤ l ≤ Λ`. -/
def mlHiddenEval {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (sigma : ℝ → ℝ) (th : MultiLayerParam Λ d → ℝ) :
    (l : ℕ) → (hl : l ≤ Λ) → ℝ → Fin (d ⟨l, Nat.lt_succ_of_le hl⟩) → ℝ
  | 0, _, x, _ => x
  | l + 1, hl, x, i => let l' : Fin Λ := ⟨l, hl⟩; sigma ((∑ j : Fin (d l'.castSucc),
      mlWeight th l' i j * mlHiddenEval sigma th l (Nat.le_of_lt hl) x j) + mlBias th l' i)

@[simp, grind =] lemma mlHiddenEval_zero {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (sigma : ℝ → ℝ)
    (th : MultiLayerParam Λ d → ℝ) (x : ℝ) (i : Fin (d 0)) :
    mlHiddenEval sigma th 0 (Nat.zero_le Λ) x i = x := rfl

@[simp, grind =] lemma mlHiddenEval_succ {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (sigma : ℝ → ℝ)
    (th : MultiLayerParam Λ d → ℝ) {l : ℕ} (hl : l + 1 ≤ Λ) (x : ℝ)
    (i : Fin (d ⟨l + 1, Nat.lt_succ_of_le hl⟩)) : mlHiddenEval sigma th (l + 1) hl x i =
      let l' : Fin Λ := ⟨l, hl⟩; sigma ((∑ j : Fin (d l'.castSucc),
        mlWeight th l' i j * mlHiddenEval sigma th l (Nat.le_of_lt hl) x j) + mlBias th l' i) := rfl

@[simp, grind =] lemma mlHiddenEval_update_outWeight {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (sigma : ℝ → ℝ) (th : MultiLayerParam Λ d → ℝ) (γ : Fin (d (Fin.last Λ))) (w : ℝ) :
    ∀ (l : ℕ) (hl : l ≤ Λ) (x : ℝ) (i : Fin (d ⟨l, Nat.lt_succ_of_le hl⟩)),
      mlHiddenEval sigma (Function.update th (mlOutWeightParam γ) w) l hl x i =
        mlHiddenEval sigma th l hl x i
  | 0, _, _, _ => rfl
  | l + 1, hl, x, i => by simp only [mlHiddenEval_succ, mlWeight_update_outWeight,
      mlBias_update_outWeight, mlHiddenEval_update_outWeight sigma th γ w l (Nat.le_of_lt hl) x]

@[simp, grind =] lemma mlHiddenEval_update_outBias {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (sigma : ℝ → ℝ) (th : MultiLayerParam Λ d → ℝ) (w : ℝ) :
    ∀ (l : ℕ) (hl : l ≤ Λ) (x : ℝ) (i : Fin (d ⟨l, Nat.lt_succ_of_le hl⟩)),
      mlHiddenEval sigma (Function.update th mlOutBiasParam w) l hl x i =
        mlHiddenEval sigma th l hl x i
  | 0, _, _, _ => rfl
  | l + 1, hl, x, i => by simp only [mlHiddenEval_succ, mlWeight_update_outBias,
      mlBias_update_outBias, mlHiddenEval_update_outBias sigma th w l (Nat.le_of_lt hl) x]

private lemma mlChainFrom_realize_eq_aux {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (sigma : ℝ → ℝ)
    (th : MultiLayerParam Λ d → ℝ) (x : ℝ) :
    ∀ (k l : ℕ) (hl : l ≤ Λ), Λ - l = k →
      (mlChainFrom th l hl).realize sigma (mlHiddenEval sigma th l hl x) 0 =
        ∑ γ : Fin (d (Fin.last Λ)),
          mlOutWeight th γ * mlHiddenEval sigma th Λ le_rfl x γ + mlOutBias th
  | 0, l, hl, hk => by
    obtain rfl : l = Λ := by omega
    rw [mlChainFrom_last, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_apply]
    simp [mlOutLayer, Matrix.mulVec, dotProduct]; rfl
  | k + 1, l, hl, hk => by
    have hlt : l < Λ := by omega
    rw [mlChainFrom_of_lt th hlt, NeuralNetwork.ANNChain.realize_cons]
    have hact : NeuralNetwork.multidimAct sigma ((mlHiddenLayer ⟨l, hlt⟩ th).eval
        (mlHiddenEval sigma th l hl x)) = mlHiddenEval sigma th (l + 1) hlt x := by
      ext i; rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply,
        mlHiddenEval_succ]; simp [mlHiddenLayer, Matrix.mulVec, dotProduct]
    rw [hact]; exact mlChainFrom_realize_eq_aux sigma th x k (l + 1) hlt (by omega)

/-- Exact correspondence between `(mlAnn hd0 th).realize` and the readout combination of
`mlHiddenEval sigma th Λ le_rfl x`. -/
theorem mlAnn_realize_eq {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (sigma : ℝ → ℝ) (hd0 : d 0 = 1)
    (th : MultiLayerParam Λ d → ℝ) (x : ℝ) :
    (mlAnn hd0 th).realize sigma (fun _ ↦ x) 0 = ∑ γ : Fin (d (Fin.last Λ)),
      mlOutWeight th γ * mlHiddenEval sigma th Λ le_rfl x γ + mlOutBias th := by
  have hcast := congrFun (NeuralNetwork.ANNChain.realize_cast hd0 rfl
    (mlChainFrom th 0 (Nat.zero_le Λ)) sigma (fun _ : Fin 1 ↦ x)) 0
  have h0 : NeuralNetwork.castVec hd0 (fun _ : Fin 1 ↦ x) =
      mlHiddenEval sigma th 0 (Nat.zero_le Λ) x := by ext i; rfl
  change ((mlChainFrom th 0 (Nat.zero_le Λ)).cast hd0 rfl).realize sigma (fun _ ↦ x) 0 = _
  rw [hcast, NeuralNetwork.castVec_apply, Fin.cast_refl, h0]
  exact mlChainFrom_realize_eq_aux sigma th x Λ 0 (Nat.zero_le Λ) (Nat.sub_zero Λ)

/-- Scalar realization formula for `mlRealize`. -/
theorem mlRealize_eq {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (sigma : ℝ → ℝ) (hd0 : d 0 = 1)
    (th : MultiLayerParam Λ d → ℝ) (x : ℝ) : mlRealize sigma hd0 th x = ∑ γ : Fin (d (Fin.last Λ)),
      mlOutWeight th γ * mlHiddenEval sigma th Λ le_rfl x γ + mlOutBias th :=
  mlAnn_realize_eq sigma hd0 th x

/-- Every hidden coordinate map `x ↦ mlHiddenEval sigma th l hl x i` inherits `ContDiff ℝ k`. -/
theorem contDiff_mlHiddenEval {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} {k : WithTop ℕ∞}
    {sigma : ℝ → ℝ} (hsigma : ContDiff ℝ k sigma) (th : MultiLayerParam Λ d → ℝ) :
    ∀ (l : ℕ) (hl : l ≤ Λ) (i : Fin (d ⟨l, Nat.lt_succ_of_le hl⟩)),
      ContDiff ℝ k (fun x ↦ mlHiddenEval sigma th l hl x i)
  | 0, _, _ => contDiff_id
  | l + 1, hl, i => by
    let l' : Fin Λ := ⟨l, hl⟩
    change ContDiff ℝ k (fun x ↦ sigma ((∑ j : Fin (d l'.castSucc), mlWeight th l' i j *
      mlHiddenEval sigma th l (Nat.le_of_lt hl) x j) + mlBias th l' i))
    exact hsigma.comp ((ContDiff.sum fun j _ ↦ contDiff_const.mul
      (contDiff_mlHiddenEval hsigma th l (Nat.le_of_lt hl) j)).add
        contDiff_const)

/-- Smoothness (`ContDiff ℝ k`) of `(mlAnn hd0 th).realize sigma` via `ANN.contDiff_realize`. -/
theorem contDiff_mlAnn_realize {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (hd0 : d 0 = 1)
    {k : WithTop ℕ∞} {sigma : ℝ → ℝ} (hsigma : ContDiff ℝ k sigma)
    (th : MultiLayerParam Λ d → ℝ) : ContDiff ℝ k ((mlAnn hd0 th).realize sigma) :=
  (mlAnn hd0 th).contDiff_realize hsigma

/-- Smoothness (`ContDiff ℝ k`) of the scalar realization `mlRealize sigma hd0 th`. -/
theorem contDiff_mlRealize {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (hd0 : d 0 = 1)
    {k : WithTop ℕ∞} {sigma : ℝ → ℝ} (hsigma : ContDiff ℝ k sigma)
    (th : MultiLayerParam Λ d → ℝ) : ContDiff ℝ k (mlRealize sigma hd0 th) :=
  (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    ((contDiff_mlAnn_realize hd0 hsigma th).comp (contDiff_pi.mpr fun _ ↦ contDiff_id))

end MultilayerArchitecture

end Papers.arxiv_2212_13531
