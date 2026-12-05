module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "Consistent
   approximations in composite optimization", arXiv:2201.05250,
   https://arxiv.org/abs/2201.05250, DOI: https://doi.org/10.1007/s10107-022-01909-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2201_05250.OptimalityRegularity

import PaperLib.Optimization.VariationalStability.InteriorConvergence
import Mathlib.Analysis.Convex.Continuous

/-!
# Inverse Problems in Machine Learning: Lifted Composite Formulation and Chain Rule

This module formalizes the multi-layer feed-forward network model, lifted composite reformulation,
exact equivalence, and scalar-activation subdifferential chain rule from Section 5 of Johannes O.
Royset, *Consistent approximations in composite optimization* (`arXiv:2201.05250`, lines 759–836;
weak consistency and ReLU/Softplus instantiations continue in `InverseLearningExamples`):

1. **Feed-forward networks and direct problem**: `FeedForwardNet`, `FeedForwardNet.layerMap`,
   `FeedForwardNet.eval`, and `directInverseObj`.
2. **Lifted composite reformulation and equivalence**: `LiftedPrimalSpace`, `LiftedTargetSpace`,
   `liftedConstraintSet`, `liftedOuter`, `liftedMap`, and `isCompositeProblem_lifted`.
3. **Scalar subdifferential chain rule**: `innerLimitingSubdiff_comp_inner_sub` and
   `convexHull_innerLimitingSubdiff_comp_inner_sub`.

## Source correspondence

Read against `Royset_consistency_approx_rev.tex`:

- Section 5 (`\eqref{eqn:actualMLproblem}`, lines 761–775): `FeedForwardNet`,
  `FeedForwardNet.layerMap`, `FeedForwardNet.eval`, `directInverseObj`.
- Section 5 (lines 776–789): `liftedConstraintSet`, `liftedOuter`, `liftedMap`,
  `isCompositeProblem_lifted`, `compositeObj_lifted_lt_top_iff`, `iInf_compositeObj_lifted_eq`,
  `isMinOn_compositeObj_lifted_iff`.
- Section 5 (lines 815–836): `innerLimitingSubdiff_comp_inner_sub`,
  `convexHull_innerLimitingSubdiff_comp_inner_sub`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2201_05250

open Filter Set Topology VariationalAnalysis
open scoped NNReal Pointwise InnerProductSpace

/-! ### Multi-Layer Feed-Forward Networks and Direct Inverse Problem -/

section FeedForwardArchitecture

/-- A `q`-layer feed-forward neural network with layer dimensions `nDim : Fin (q + 1) → ℕ`,
affine weight matrices `weight k`, bias vectors `bias k`, and coordinatewise scalar activation
functions `activation k j : ℝ → ℝ`. -/
@[ext]
structure FeedForwardNet (q : ℕ) (nDim : Fin (q + 1) → ℕ) where
  /-- Weight matrix of layer `k`, mapping `ℝ^{nDim k.castSucc}` to `ℝ^{nDim k.succ}`. -/
  weight : ∀ k : Fin q, Matrix (Fin (nDim k.succ)) (Fin (nDim k.castSucc)) ℝ
  /-- Bias vector of layer `k` in `EuclideanSpace ℝ (Fin (nDim k.succ))`. -/
  bias : ∀ k : Fin q, EuclideanSpace ℝ (Fin (nDim k.succ))
  /-- Coordinatewise scalar activation function at neuron `j` of layer `k`. -/
  activation : ∀ k : Fin q, Fin (nDim k.succ) → ℝ → ℝ

section SingleNet
variable {q : ℕ} {nDim : Fin (q + 1) → ℕ}

/-- Coordinatewise activation map `G_k : ℝ^{n_k} → ℝ^{n_k}` at layer `k`. -/
def FeedForwardNet.activationMap (N : FeedForwardNet q nDim) (k : Fin q)
    (y : EuclideanSpace ℝ (Fin (nDim k.succ))) : EuclideanSpace ℝ (Fin (nDim k.succ)) :=
  WithLp.toLp 2 fun j ↦ N.activation k j (y.ofLp j)
@[simp, grind =] theorem FeedForwardNet.activationMap_ofLp (N : FeedForwardNet q nDim) (k : Fin q)
    (y : EuclideanSpace ℝ (Fin (nDim k.succ))) (j : Fin (nDim k.succ)) :
    (N.activationMap k y).ofLp j = N.activation k j (y.ofLp j) := rfl

/-- Single-layer mapping `F_k(x) = G_k(A_k x + b_k)` at layer `k`. -/
def FeedForwardNet.layerMap (N : FeedForwardNet q nDim) (k : Fin q)
    (x : EuclideanSpace ℝ (Fin (nDim k.castSucc))) : EuclideanSpace ℝ (Fin (nDim k.succ)) :=
  N.activationMap k (WithLp.toLp 2 ((N.weight k).mulVec x.ofLp) + N.bias k)
@[simp, grind =] theorem FeedForwardNet.layerMap_ofLp (N : FeedForwardNet q nDim) (k : Fin q)
    (x : EuclideanSpace ℝ (Fin (nDim k.castSucc))) (j : Fin (nDim k.succ)) :
    (N.layerMap k x).ofLp j =
      N.activation k j (((N.weight k).mulVec x.ofLp) j + (N.bias k).ofLp j) := rfl

/-- Cumulative forward evaluation up to stage `m : Fin (q + 1)`. -/
def FeedForwardNet.evalUpTo (N : FeedForwardNet q nDim) :
    ∀ m : Fin (q + 1), EuclideanSpace ℝ (Fin (nDim 0)) → EuclideanSpace ℝ (Fin (nDim m)) :=
  Fin.induction (fun x₀ ↦ x₀) (fun k prev x₀ ↦ N.layerMap k (prev x₀))
@[simp, grind =] theorem FeedForwardNet.evalUpTo_zero (N : FeedForwardNet q nDim)
    (x₀ : EuclideanSpace ℝ (Fin (nDim 0))) : N.evalUpTo 0 x₀ = x₀ := rfl
@[simp, grind =] theorem FeedForwardNet.evalUpTo_succ (N : FeedForwardNet q nDim) (k : Fin q)
    (x₀ : EuclideanSpace ℝ (Fin (nDim 0))) :
    N.evalUpTo k.succ x₀ = N.layerMap k (N.evalUpTo k.castSucc x₀) := by
  simp [FeedForwardNet.evalUpTo]

/-- Composed `q`-layer network mapping `F = F_q ∘ ⋯ ∘ F_1`. -/
def FeedForwardNet.eval (N : FeedForwardNet q nDim) (x₀ : EuclideanSpace ℝ (Fin (nDim 0))) :
    EuclideanSpace ℝ (Fin (nDim (Fin.last q))) := N.evalUpTo (Fin.last q) x₀
@[simp, grind =] theorem FeedForwardNet.eval_apply (N : FeedForwardNet q nDim)
    (x₀ : EuclideanSpace ℝ (Fin (nDim 0))) : N.eval x₀ = N.evalUpTo (Fin.last q) x₀ := rfl
end SingleNet

/-- Concatenates an `s`-tuple of network outputs into `EuclideanSpace ℝ (Fin (s * nOut))`. -/
def packNetOutputs {s nOut : ℕ} (y : Fin s → EuclideanSpace ℝ (Fin nOut)) :
    EuclideanSpace ℝ (Fin (s * nOut)) :=
  WithLp.toLp 2 fun idx ↦ (y (finProdFinEquiv.symm idx).1).ofLp (finProdFinEquiv.symm idx).2
theorem packNetOutputs_ofLp {s nOut : ℕ} (y : Fin s → EuclideanSpace ℝ (Fin nOut))
    (idx : Fin (s * nOut)) : (packNetOutputs y).ofLp idx =
      (y (finProdFinEquiv.symm idx).1).ofLp (finProdFinEquiv.symm idx).2 := rfl

/-- Extracts the `i`-th network output block from `z₀ : EuclideanSpace ℝ (Fin (s * nOut))`. -/
def unpackNetOutputs {s nOut : ℕ} (z₀ : EuclideanSpace ℝ (Fin (s * nOut))) (i : Fin s) :
    EuclideanSpace ℝ (Fin nOut) := WithLp.toLp 2 fun j ↦ z₀.ofLp (finProdFinEquiv (i, j))
@[simp, grind =] theorem unpackNetOutputs_ofLp {s nOut : ℕ}
    (z₀ : EuclideanSpace ℝ (Fin (s * nOut))) (i : Fin s) (j : Fin nOut) :
    (unpackNetOutputs z₀ i).ofLp j = z₀.ofLp (finProdFinEquiv (i, j)) := rfl
@[simp, grind =] theorem unpackNetOutputs_packNetOutputs {s nOut : ℕ}
    (y : Fin s → EuclideanSpace ℝ (Fin nOut)) (i : Fin s) :
    unpackNetOutputs (packNetOutputs y) i = y i := by
  ext j; simp only [unpackNetOutputs_ofLp, packNetOutputs_ofLp, Equiv.symm_apply_apply]
@[simp, grind =] theorem packNetOutputs_unpackNetOutputs {s nOut : ℕ}
    (z₀ : EuclideanSpace ℝ (Fin (s * nOut))) : packNetOutputs (unpackNetOutputs z₀) = z₀ := by
  ext idx; simp only [packNetOutputs_ofLp, unpackNetOutputs_ofLp, Prod.mk.eta,
    Equiv.apply_symm_apply]

/-- Direct extended-real objective `ι_{XHat}(x₀) + hHat(F_1(x₀), ..., F_s(x₀))` over `x₀`. -/
def directInverseObj {s q : ℕ} {nDim : Fin (q + 1) → ℕ}
    (XHat : Set (EuclideanSpace ℝ (Fin (nDim 0))))
    (hHat : EuclideanSpace ℝ (Fin (s * nDim (Fin.last q))) → ℝ)
    (net : Fin s → FeedForwardNet q nDim) (x₀ : EuclideanSpace ℝ (Fin (nDim 0))) : EReal :=
  charIndicator XHat x₀ + (hHat (packNetOutputs fun i ↦ (net i).eval x₀) : EReal)
@[simp, grind =] theorem directInverseObj_apply {s q : ℕ} {nDim : Fin (q + 1) → ℕ}
    (XHat : Set (EuclideanSpace ℝ (Fin (nDim 0))))
    (hHat : EuclideanSpace ℝ (Fin (s * nDim (Fin.last q))) → ℝ)
    (net : Fin s → FeedForwardNet q nDim) (x₀ : EuclideanSpace ℝ (Fin (nDim 0))) :
    directInverseObj XHat hHat net x₀ =
      charIndicator XHat x₀ + (hHat (packNetOutputs fun i ↦ (net i).eval x₀) : EReal) := rfl
end FeedForwardArchitecture

/-! ### Lifted Euclidean Coordinates and Composite Problem Equivalence -/

section LiftedFormulation
/-- Lifted primal Euclidean space `ℝ^{n_0 + s r}` where `r = ∑ k, nDim k.succ`. -/
abbrev LiftedPrimalSpace (s q : ℕ) (nDim : Fin (q + 1) → ℕ) :=
  EuclideanSpace ℝ (Fin (nDim 0 + s * ∑ k : Fin q, nDim k.succ))

/-- Lifted target Euclidean space `ℝ^{s n_q + s r}` where `r = ∑ k, nDim k.succ`. -/
abbrev LiftedTargetSpace (s q : ℕ) (nDim : Fin (q + 1) → ℕ) :=
  EuclideanSpace ℝ (Fin (s * nDim (Fin.last q) + s * ∑ k : Fin q, nDim k.succ))

/-- Index equivalence identifying `Fin (nDim 0) ⊕ (Fin s × (Σ k : Fin q, Fin (nDim k.succ)))`
with `Fin (nDim 0 + s * ∑ k : Fin q, nDim k.succ)`. -/
def liftedPrimalIdxEquiv (s q : ℕ) (nDim : Fin (q + 1) → ℕ) :
    Fin (nDim 0) ⊕ (Fin s × (Σ k : Fin q, Fin (nDim k.succ))) ≃
      Fin (nDim 0 + s * ∑ k : Fin q, nDim k.succ) :=
  ((Equiv.refl (Fin (nDim 0))).sumCongr
    (((Equiv.refl (Fin s)).prodCongr finSigmaFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv

/-- Index equivalence identifying `Fin s × (Σ k : Fin q, Fin (nDim k.succ))` with
`Fin (s * ∑ k : Fin q, nDim k.succ)`. -/
def liftedResidualIdxEquiv (s q : ℕ) (nDim : Fin (q + 1) → ℕ) :
    Fin s × (Σ k : Fin q, Fin (nDim k.succ)) ≃ Fin (s * ∑ k : Fin q, nDim k.succ) :=
  ((Equiv.refl (Fin s)).prodCongr finSigmaFinEquiv).trans finProdFinEquiv

/-- Head block `z₀ ∈ EuclideanSpace ℝ (Fin m₀)` of `z ∈ EuclideanSpace ℝ (Fin (m₀ + m₁))`. -/
def splitHead {m₀ m₁ : ℕ} (z : EuclideanSpace ℝ (Fin (m₀ + m₁))) : EuclideanSpace ℝ (Fin m₀) :=
  WithLp.toLp 2 fun p ↦ z.ofLp (finSumFinEquiv (.inl p))

@[simp, grind =] theorem splitHead_ofLp {m₀ m₁ : ℕ} (z : EuclideanSpace ℝ (Fin (m₀ + m₁)))
    (p : Fin m₀) : (splitHead z).ofLp p = z.ofLp (finSumFinEquiv (.inl p)) := rfl

/-- Tail block `(z_1, ..., z_s)` in `EuclideanSpace ℝ (Fin m₁)` of `z`. -/
def splitTail {m₀ m₁ : ℕ} (z : EuclideanSpace ℝ (Fin (m₀ + m₁))) : EuclideanSpace ℝ (Fin m₁) :=
  WithLp.toLp 2 fun p ↦ z.ofLp (finSumFinEquiv (.inr p))

@[simp, grind =] theorem splitTail_ofLp {m₀ m₁ : ℕ} (z : EuclideanSpace ℝ (Fin (m₀ + m₁)))
    (p : Fin m₁) : (splitTail z).ofLp p = z.ofLp (finSumFinEquiv (.inr p)) := rfl

section LiftedDefs
variable {s q : ℕ} {nDim : Fin (q + 1) → ℕ}

/-- Extracts the input component `x₀ ∈ EuclideanSpace ℝ (Fin (nDim 0))` from `x`. -/
def liftedInput (x : LiftedPrimalSpace s q nDim) : EuclideanSpace ℝ (Fin (nDim 0)) :=
  WithLp.toLp 2 fun j ↦ x.ofLp (liftedPrimalIdxEquiv s q nDim (.inl j))

/-- Extracts the auxiliary layer-`k` vector `x_{1,i,k}` of network `i` from `x`. -/
def liftedLayer (x : LiftedPrimalSpace s q nDim) (i : Fin s) (k : Fin q) :
    EuclideanSpace ℝ (Fin (nDim k.succ)) :=
  WithLp.toLp 2 fun j ↦ x.ofLp (liftedPrimalIdxEquiv s q nDim (.inr (i, ⟨k, j⟩)))
@[simp, grind =] theorem liftedLayer_ofLp (x : LiftedPrimalSpace s q nDim) (i : Fin s) (k : Fin q)
    (j : Fin (nDim k.succ)) :
    (liftedLayer x i k).ofLp j = x.ofLp (liftedPrimalIdxEquiv s q nDim (.inr (i, ⟨k, j⟩))) := rfl

/-- Assembles a lifted primal vector `x = (x₀, x₁)` from `x₀` and layer vectors `x₁ i k`. -/
def mkLiftedPrimal (x₀ : EuclideanSpace ℝ (Fin (nDim 0)))
    (x₁ : Fin s → ∀ k : Fin q, EuclideanSpace ℝ (Fin (nDim k.succ))) :
    LiftedPrimalSpace s q nDim :=
  WithLp.toLp 2 fun idx ↦ match (liftedPrimalIdxEquiv s q nDim).symm idx with
    | .inl j => x₀.ofLp j | .inr (i, ⟨k, j⟩) => (x₁ i k).ofLp j
theorem mkLiftedPrimal_ofLp (x₀ : EuclideanSpace ℝ (Fin (nDim 0)))
    (x₁ : Fin s → ∀ k : Fin q, EuclideanSpace ℝ (Fin (nDim k.succ)))
    (idx : Fin (nDim 0 + s * ∑ k : Fin q, nDim k.succ)) :
    (mkLiftedPrimal x₀ x₁).ofLp idx = match (liftedPrimalIdxEquiv s q nDim).symm idx with
      | .inl j => x₀.ofLp j | .inr (i, ⟨k, j⟩) => (x₁ i k).ofLp j := rfl
@[simp, grind =] theorem liftedInput_mkLiftedPrimal (x₀ : EuclideanSpace ℝ (Fin (nDim 0)))
    (x₁ : Fin s → ∀ k : Fin q, EuclideanSpace ℝ (Fin (nDim k.succ))) :
    liftedInput (mkLiftedPrimal x₀ x₁) = x₀ := by ext j; simp [liftedInput, mkLiftedPrimal]
@[simp, grind =] theorem liftedLayer_mkLiftedPrimal (x₀ : EuclideanSpace ℝ (Fin (nDim 0)))
    (x₁ : Fin s → ∀ k : Fin q, EuclideanSpace ℝ (Fin (nDim k.succ))) (i : Fin s) (k : Fin q) :
    liftedLayer (mkLiftedPrimal x₀ x₁) i k = x₁ i k := by ext j; simp [mkLiftedPrimal]
@[simp, grind =] theorem mkLiftedPrimal_eta (x : LiftedPrimalSpace s q nDim) :
    mkLiftedPrimal (liftedInput x) (liftedLayer x) = x := by
  ext idx; simp only [mkLiftedPrimal]
  rcases h : (liftedPrimalIdxEquiv s q nDim).symm idx with j | ⟨i, ⟨k, j⟩⟩
  · simp [liftedInput, ← (liftedPrimalIdxEquiv s q nDim).eq_symm_apply.1 h.symm]
  · simp [← (liftedPrimalIdxEquiv s q nDim).eq_symm_apply.1 h.symm]

/-- Stage vector `x_{1,i,m}` with `x_{1,i,0} = x₀` at `m = 0` and `x_{1,i,k}` at `m = k.succ`. -/
def liftedStageVec (x : LiftedPrimalSpace s q nDim) (i : Fin s) (m : Fin (q + 1)) :
    EuclideanSpace ℝ (Fin (nDim m)) := Fin.cases (liftedInput x) (fun k ↦ liftedLayer x i k) m
@[simp, grind =] theorem liftedStageVec_zero (x : LiftedPrimalSpace s q nDim) (i : Fin s) :
    liftedStageVec x i 0 = liftedInput x := rfl
@[simp, grind =] theorem liftedStageVec_succ (x : LiftedPrimalSpace s q nDim) (i : Fin s)
    (k : Fin q) : liftedStageVec x i k.succ = liftedLayer x i k := by simp [liftedStageVec]

/-- Canonical forward-pass lifted vector `(x₀, ((net i).evalUpTo k.succ x₀)_{i, k})`. -/
def forwardPassLifted (net : Fin s → FeedForwardNet q nDim)
    (x₀ : EuclideanSpace ℝ (Fin (nDim 0))) : LiftedPrimalSpace s q nDim :=
  mkLiftedPrimal x₀ fun i k ↦ (net i).evalUpTo k.succ x₀
theorem forwardPassLifted_def (net : Fin s → FeedForwardNet q nDim)
    (x₀ : EuclideanSpace ℝ (Fin (nDim 0))) :
    forwardPassLifted net x₀ = mkLiftedPrimal x₀ fun i k ↦ (net i).evalUpTo k.succ x₀ := rfl
@[simp, grind =] theorem liftedStageVec_forwardPassLifted (net : Fin s → FeedForwardNet q nDim)
    (x₀ : EuclideanSpace ℝ (Fin (nDim 0))) (i : Fin s) (m : Fin (q + 1)) :
    liftedStageVec (forwardPassLifted net x₀) i m = (net i).evalUpTo m x₀ :=
  Fin.cases (by simp [forwardPassLifted]) (fun k ↦ by simp [forwardPassLifted]) m

/-- Lifted constraint set `X = {x | liftedInput x ∈ XHat}` corresponding to `XHat × ℝ^{s r}`. -/
def liftedConstraintSet (s q : ℕ) (nDim : Fin (q + 1) → ℕ)
    (XHat : Set (EuclideanSpace ℝ (Fin (nDim 0)))) : Set (LiftedPrimalSpace s q nDim) :=
  {x | liftedInput x ∈ XHat}
@[simp, grind =] theorem mem_liftedConstraintSet_iff
    {XHat : Set (EuclideanSpace ℝ (Fin (nDim 0)))} {x : LiftedPrimalSpace s q nDim} :
    x ∈ liftedConstraintSet s q nDim XHat ↔ liftedInput x ∈ XHat := Iff.rfl

/-- Residual vector `G_{i,k}(A_{i,k} x_{1,i,k-1} + b_{i,k}) - x_{1,i,k}` of network `i` at `k`. -/
def liftedNetResidual (N : FeedForwardNet q nDim) (x : LiftedPrimalSpace s q nDim)
    (i : Fin s) (k : Fin q) : EuclideanSpace ℝ (Fin (nDim k.succ)) :=
  N.layerMap k (liftedStageVec x i k.castSucc) - liftedLayer x i k

theorem liftedNetResidual_def (N : FeedForwardNet q nDim) (x : LiftedPrimalSpace s q nDim)
    (i : Fin s) (k : Fin q) :
    liftedNetResidual N x i k = N.layerMap k (liftedStageVec x i k.castSucc) - liftedLayer x i k :=
  rfl

/-- Lifted inner mapping `F(x) = (x_{1,1,q}, ..., x_{1,s,q}, H_1(x), ..., H_s(x))`. -/
def liftedMap (net : Fin s → FeedForwardNet q nDim) (x : LiftedPrimalSpace s q nDim) :
    LiftedTargetSpace s q nDim :=
  WithLp.toLp 2 fun idx ↦ match finSumFinEquiv.symm idx with
    | .inl p => (packNetOutputs fun i ↦ liftedStageVec x i (Fin.last q)).ofLp p
    | .inr p =>
      let qIdx := (liftedResidualIdxEquiv s q nDim).symm p
      (liftedNetResidual (net qIdx.1) x qIdx.1 qIdx.2.1).ofLp qIdx.2.2

theorem liftedMap_ofLp (net : Fin s → FeedForwardNet q nDim) (x : LiftedPrimalSpace s q nDim)
    (idx : Fin (s * nDim (Fin.last q) + s * ∑ k : Fin q, nDim k.succ)) :
    (liftedMap net x).ofLp idx = match finSumFinEquiv.symm idx with
      | .inl p => (packNetOutputs fun i ↦ liftedStageVec x i (Fin.last q)).ofLp p
      | .inr p =>
        let qIdx := (liftedResidualIdxEquiv s q nDim).symm p
        (liftedNetResidual (net qIdx.1) x qIdx.1 qIdx.2.1).ofLp qIdx.2.2 := rfl

/-- Lifted outer convex function `h(z) = (hHat(z₀) : EReal) + charIndicator {0}(z_1, ..., z_s)`. -/
def liftedOuter (s q : ℕ) (nDim : Fin (q + 1) → ℕ)
    (hHat : EuclideanSpace ℝ (Fin (s * nDim (Fin.last q))) → ℝ)
    (z : LiftedTargetSpace s q nDim) : EReal :=
  (hHat (splitHead z) : EReal) + charIndicator {0} (splitTail z)

@[simp, grind =] theorem liftedOuter_apply
    (hHat : EuclideanSpace ℝ (Fin (s * nDim (Fin.last q))) → ℝ) (z : LiftedTargetSpace s q nDim) :
    liftedOuter s q nDim hHat z =
      (hHat (splitHead z) : EReal) + charIndicator {0} (splitTail z) := rfl

/-- Continuity of the primal input block projection `liftedInput`. -/
theorem continuous_liftedInput : Continuous (liftedInput (s := s) (q := q) (nDim := nDim)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    PiLp.continuous_apply 2 _ (liftedPrimalIdxEquiv s q nDim (.inl j)))

/-- Continuity of the head block projection `splitHead`. -/
theorem continuous_splitHead {m₀ m₁ : ℕ} : Continuous (splitHead (m₀ := m₀) (m₁ := m₁)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
    PiLp.continuous_apply 2 _ (finSumFinEquiv (.inl p)))

/-- Continuity of the tail block projection `splitTail`. -/
theorem continuous_splitTail {m₀ m₁ : ℕ} : Continuous (splitTail (m₀ := m₀) (m₁ := m₁)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
    PiLp.continuous_apply 2 _ (finSumFinEquiv (.inr p)))

/-- Every finite convex function on `EuclideanSpace ℝ (Fin m₀)` defines a functional in `InGamma0`
upon coercion to `EReal`. -/
theorem inGamma0_coe_of_convexOn_univ {m₀ : ℕ} {f : EuclideanSpace ℝ (Fin m₀) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    InGamma0 (fun z : EuclideanSpace ℝ (Fin m₀) ↦ (f z : EReal)) := by
  have hcont := continuousOn_univ.1 (interior_univ (X := EuclideanSpace ℝ (Fin m₀)) ▸
    hf.continuousOn_interior)
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous,
    fun ⟨z₁, t₁⟩ h₁ ⟨z₂, t₂⟩ h₂ a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    at h₁ h₂ ⊢
  exact (hf.2 (mem_univ z₁) (mem_univ z₂) ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb))

/-- The lifted outer functional `liftedOuter s q nDim hHat` belongs to `InGamma0` whenever `hHat`
is convex on `Set.univ`. -/
theorem inGamma0_liftedOuter {hHat : EuclideanSpace ℝ (Fin (s * nDim (Fin.last q))) → ℝ}
    (hh : ConvexOn ℝ Set.univ hHat) : InGamma0 (liftedOuter s q nDim hHat) := by
  have hh0 := inGamma0_coe_of_convexOn_univ hh
  have htail0 : splitTail (0 : LiftedTargetSpace s q nDim) = 0 := by ext p; rfl
  refine ⟨⟨fun _ ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, charIndicator_ne_bot _ _⟩,
    0, by simp [liftedOuter, htail0]⟩,
    (hh0.lowerSemicontinuous.comp continuous_splitHead).add'
      ((lowerSemicontinuous_charIndicator_iff.2 isClosed_singleton).comp continuous_splitTail)
      fun _ ↦ EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _)),
    fun ⟨z₁, t₁⟩ h₁ ⟨z₂, t₂⟩ h₂ a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq, liftedOuter_apply, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    at h₁ h₂ ⊢
  have htz {z : LiftedTargetSpace s q nDim} {t : ℝ}
      (h : (hHat (splitHead z) : EReal) + charIndicator {0} (splitTail z) ≤ (t : EReal)) :
      splitTail z = 0 := by
    by_contra hne; rw [charIndicator_of_notMem hne, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      at h; exact EReal.coe_ne_top t (top_le_iff.1 h)
  have ht₁ := htz h₁; have ht₂ := htz h₂
  have htc : splitTail (a • z₁ + b • z₂) = 0 := by
    rw [show splitTail (a • z₁ + b • z₂) = a • splitTail z₁ + b • splitTail z₂ by ext p; simp,
      ht₁, ht₂, smul_zero, smul_zero, add_zero]
  have hhc : splitHead (a • z₁ + b • z₂) = a • splitHead z₁ + b • splitHead z₂ := by ext p; simp
  rw [ht₁, charIndicator_of_mem rfl, add_zero, EReal.coe_le_coe_iff] at h₁
  rw [ht₂, charIndicator_of_mem rfl, add_zero, EReal.coe_le_coe_iff] at h₂
  rw [htc, charIndicator_of_mem rfl, add_zero, hhc, EReal.coe_le_coe_iff]
  exact (hh.2 (mem_univ _) (mem_univ _) ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb))

private lemma locallyLipschitz_piLp_of_coords {n m : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hcoord : ∀ j : Fin m, LocallyLipschitz (fun x ↦ (G x).ofLp j)) : LocallyLipschitz G := by
  intro x; choose K U hU_nhds hU_lip using fun j : Fin m ↦ hcoord j x
  let M : ℝ≥0 := Finset.univ.sup K
  refine ⟨(m : ℝ≥0) * M, ⋂ j : Fin m, U j, Filter.iInter_mem.2 hU_nhds,
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  simp only [NNReal.coe_mul, NNReal.coe_natCast, dist_eq_norm]
  rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hsq : ∀ j : Fin m, ‖(G u - G v).ofLp j‖ ^ 2 ≤ ((M : ℝ) * ‖u - v‖) ^ 2 := fun j ↦ by
    have hj : ‖(G u - G v).ofLp j‖ ≤ (K j : ℝ) * ‖u - v‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using
        (hU_lip j).dist_le_mul u (mem_iInter.1 hu j) v (mem_iInter.1 hv j)
    have hK_le : (K j : ℝ) ≤ (M : ℝ) := by exact_mod_cast Finset.le_sup (Finset.mem_univ j)
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hj.trans (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _))) 2
  have hm_le : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    rcases m with _ | m'; · simp
    · have h1 : (1 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m'
      nlinarith
  exact (Finset.sum_le_sum fun j _ ↦ hsq j).trans (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ((m : ℝ) * (M : ℝ) * ‖u - v‖) ^ 2 = (m : ℝ) ^ 2 * ((M : ℝ) * ‖u - v‖) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hm_le (sq_nonneg _))

/-- Flat coordinate index in `LiftedPrimalSpace s q nDim` of entry `j` of stage `m` for `i`. -/
def stageCoordIdx (s q : ℕ) (nDim : Fin (q + 1) → ℕ) (i : Fin s) :
    ∀ m : Fin (q + 1), Fin (nDim m) → Fin (nDim 0 + s * ∑ k : Fin q, nDim k.succ) :=
  Fin.cases (fun j ↦ liftedPrimalIdxEquiv s q nDim (.inl j))
    (fun k j ↦ liftedPrimalIdxEquiv s q nDim (.inr (i, ⟨k, j⟩)))

/-- Coordinate lookup of `liftedStageVec x i m` via `stageCoordIdx`. -/
theorem liftedStageVec_ofLp_eq (x : LiftedPrimalSpace s q nDim)
    (i : Fin s) (m : Fin (q + 1)) (j : Fin (nDim m)) :
    (liftedStageVec x i m).ofLp j = x.ofLp (stageCoordIdx s q nDim i m j) :=
  Fin.cases (fun _ ↦ rfl) (fun k j' ↦ by simp [liftedStageVec, stageCoordIdx, liftedLayer]) m j

/-- Inner product with the `idx`-th standard basis vector extracts coordinate `idx`. -/
theorem inner_single_one_left {n : ℕ} (idx : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.single idx (1 : ℝ), x⟫_ℝ = x.ofLp idx := by
  rw [PiLp.inner_apply, Finset.sum_eq_single idx]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ idx) h

/-- Embeds a stage-`m` vector of network `i` into `LiftedPrimalSpace s q nDim`. -/
def embedStageVec (s q : ℕ) (nDim : Fin (q + 1) → ℕ) (i : Fin s) (m : Fin (q + 1))
    (v : EuclideanSpace ℝ (Fin (nDim m))) : LiftedPrimalSpace s q nDim :=
  ∑ j : Fin (nDim m), v.ofLp j • EuclideanSpace.single (stageCoordIdx s q nDim i m j) (1 : ℝ)

theorem embedStageVec_def (i : Fin s) (m : Fin (q + 1)) (v : EuclideanSpace ℝ (Fin (nDim m))) :
    embedStageVec s q nDim i m v =
      ∑ j : Fin (nDim m), v.ofLp j • EuclideanSpace.single (stageCoordIdx s q nDim i m j) (1 : ℝ) :=
  rfl

private lemma inner_embedStageVec (i : Fin s) (m : Fin (q + 1))
    (v : EuclideanSpace ℝ (Fin (nDim m))) (x : LiftedPrimalSpace s q nDim) :
    ⟪embedStageVec s q nDim i m v, x⟫_ℝ = ⟪v, liftedStageVec x i m⟫_ℝ := by
  rw [embedStageVec, sum_inner]; simp_rw [real_inner_smul_left, inner_single_one_left]
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [liftedStageVec_ofLp_eq, mul_comm]

/-- Represents coordinate `j` of `liftedNetResidual N x i k` as `g(⟪c, x⟫ + b) - ⟪e, x⟫`. -/
theorem liftedNetResidual_ofLp_eq_inner (N : FeedForwardNet q nDim)
    (x : LiftedPrimalSpace s q nDim) (i : Fin s) (k : Fin q) (j : Fin (nDim k.succ)) :
    (liftedNetResidual N x i k).ofLp j =
      N.activation k j
        (⟪embedStageVec s q nDim i k.castSucc (WithLp.toLp 2 (fun l ↦ N.weight k j l)), x⟫_ℝ +
          (N.bias k).ofLp j) -
      ⟪EuclideanSpace.single (stageCoordIdx s q nDim i k.succ j) (1 : ℝ), x⟫_ℝ := by
  rw [inner_embedStageVec, inner_single_one_left, ← liftedStageVec_ofLp_eq, liftedStageVec_succ]
  have hmul : ⟪WithLp.toLp 2 (fun l ↦ N.weight k j l), liftedStageVec x i k.castSucc⟫_ℝ =
      ((N.weight k).mulVec (liftedStageVec x i k.castSucc).ofLp) j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hmul]; rfl

/-- Every scalar affine functional `x ↦ ⟪c, x⟫ + b` on `EuclideanSpace ℝ (Fin n)` is locally
Lipschitz. -/
theorem locallyLipschitz_inner_const {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    LocallyLipschitz (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪c, x⟫_ℝ + b) :=
  (LipschitzWith.of_dist_le_mul (K := ‖c‖₊) fun u v ↦ by
    simpa [Real.dist_eq, dist_eq_norm, ← inner_sub_right] using
      abs_real_inner_le_norm c (u - v)).locallyLipschitz

private lemma locallyLipschitz_liftedMap {net : Fin s → FeedForwardNet q nDim}
    (hg : ∀ i k j, LocallyLipschitz ((net i).activation k j)) :
    LocallyLipschitz (liftedMap net) := by
  refine locallyLipschitz_piLp_of_coords fun idx ↦ ?_
  rcases h : finSumFinEquiv.symm idx with p | p
  · have hcoord : (fun x ↦ (liftedMap net x).ofLp idx) =
        fun x ↦ x.ofLp (stageCoordIdx s q nDim (finProdFinEquiv.symm p).1 (Fin.last q)
          (finProdFinEquiv.symm p).2) := by
      ext x; simp [liftedMap, packNetOutputs_ofLp, h, liftedStageVec_ofLp_eq]
    rw [hcoord]; exact (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
      simpa [one_mul, dist_eq_norm] using PiLp.norm_apply_le (u - v) _).locallyLipschitz
  · let qIdx := (liftedResidualIdxEquiv s q nDim).symm p
    let cVec : LiftedPrimalSpace s q nDim := embedStageVec s q nDim qIdx.1 qIdx.2.1.castSucc
      (WithLp.toLp 2 fun l ↦ (net qIdx.1).weight qIdx.2.1 qIdx.2.2 l)
    let eVec : LiftedPrimalSpace s q nDim :=
      EuclideanSpace.single (stageCoordIdx s q nDim qIdx.1 qIdx.2.1.succ qIdx.2.2) (1 : ℝ)
    have hcoord : (fun x ↦ (liftedMap net x).ofLp idx) =
        (fun x ↦ (net qIdx.1).activation qIdx.2.1 qIdx.2.2
          (⟪cVec, x⟫_ℝ + ((net qIdx.1).bias qIdx.2.1).ofLp qIdx.2.2)) +
        -(fun x ↦ ⟪eVec, x⟫_ℝ + 0) := by
      ext x; simp only [liftedMap, h, Pi.add_apply, Pi.neg_apply, add_zero, ← sub_eq_add_neg]
      exact liftedNetResidual_ofLp_eq_inner (net qIdx.1) x qIdx.1 qIdx.2.1 qIdx.2.2
    rw [hcoord, locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    have h1 := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 ((hg qIdx.1 qIdx.2.1 qIdx.2.2
      ).comp (locallyLipschitz_inner_const cVec (((net qIdx.1).bias qIdx.2.1).ofLp qIdx.2.2)))
    have h2 :=
      locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (locallyLipschitz_inner_const eVec 0)
    exact fun x ↦ (h1 x).add (h2 x).neg

/-- The lifted inverse machine learning problem satisfies `IsCompositeProblem` whenever `XHat` is
nonempty and closed, `hHat` is convex on `Set.univ`, and every scalar activation is locally
Lipschitz. -/
theorem isCompositeProblem_lifted {XHat : Set (EuclideanSpace ℝ (Fin (nDim 0)))}
    {hHat : EuclideanSpace ℝ (Fin (s * nDim (Fin.last q))) → ℝ}
    {net : Fin s → FeedForwardNet q nDim} (hX_ne : XHat.Nonempty) (hX_cl : IsClosed XHat)
    (hh : ConvexOn ℝ Set.univ hHat) (hg : ∀ i k j, LocallyLipschitz ((net i).activation k j)) :
    IsCompositeProblem (liftedConstraintSet s q nDim XHat) (liftedOuter s q nDim hHat)
      (liftedMap net) := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  exact ⟨⟨mkLiftedPrimal x₀ 0, by simp [hx₀]⟩, hX_cl.preimage continuous_liftedInput,
    inGamma0_liftedOuter hh, locallyLipschitz_liftedMap hg⟩

/-- Vanishing of all layer residuals of network `i` is equivalent to every auxiliary layer vector
`liftedLayer x i k` equaling `(net i).evalUpTo k.succ (liftedInput x)`. -/
theorem liftedNetResidual_eq_zero_iff (net : Fin s → FeedForwardNet q nDim)
    (x : LiftedPrimalSpace s q nDim) (i : Fin s) :
    (∀ k : Fin q, liftedNetResidual (net i) x i k = 0) ↔
      ∀ k : Fin q, liftedLayer x i k = (net i).evalUpTo k.succ (liftedInput x) := by
  refine ⟨fun h0 ↦ ?_, fun hlayer k ↦ ?_⟩
  · have hstage : ∀ m : Fin (q + 1), liftedStageVec x i m = (net i).evalUpTo m (liftedInput x) :=
      Fin.induction rfl fun k ih ↦ by
        rw [liftedStageVec_succ, (net i).evalUpTo_succ, ← ih]; exact (sub_eq_zero.1 (h0 k)).symm
    exact fun k ↦ by simpa using hstage k.succ
  · rw [liftedNetResidual, hlayer k, (net i).evalUpTo_succ, sub_eq_zero]
    exact congrArg ((net i).layerMap k)
      (Fin.cases rfl (fun k' ↦ (liftedStageVec_succ x i k').trans (hlayer k')) k.castSucc)

private lemma splitTail_liftedMap_eq_zero_iff (net : Fin s → FeedForwardNet q nDim)
    (x : LiftedPrimalSpace s q nDim) :
    splitTail (liftedMap net x) = 0 ↔ x = forwardPassLifted net (liftedInput x) := by
  have htail : splitTail (liftedMap net x) = 0 ↔
      ∀ (i : Fin s) (k : Fin q), liftedNetResidual (net i) x i k = 0 := by
    refine ⟨fun h0 i k ↦ ?_, fun hall ↦ ?_⟩
    · ext j; have hp := congrArg (fun v ↦ v.ofLp (liftedResidualIdxEquiv s q nDim (i, ⟨k, j⟩))) h0
      simp only [splitTail_ofLp, liftedMap_ofLp, Equiv.symm_apply_apply, PiLp.zero_apply] at hp
      have hq := (liftedResidualIdxEquiv s q nDim).symm_apply_apply (i, ⟨k, j⟩)
      generalize (liftedResidualIdxEquiv s q nDim).symm
        ((liftedResidualIdxEquiv s q nDim) (i, ⟨k, j⟩)) = qIdx at hp hq
      subst hq; exact hp
    · ext p; simp only [splitTail_ofLp, liftedMap_ofLp, Equiv.symm_apply_apply, PiLp.zero_apply]
      let qIdx := (liftedResidualIdxEquiv s q nDim).symm p
      exact congrArg (fun v ↦ v.ofLp qIdx.2.2) (hall qIdx.1 qIdx.2.1)
  rw [htail]; simp_rw [liftedNetResidual_eq_zero_iff]
  refine ⟨fun hall ↦ ?_, fun hx i k ↦ by
    simpa [forwardPassLifted] using congrArg (fun z ↦ liftedLayer z i k) hx⟩
  conv_lhs => rw [← mkLiftedPrimal_eta x]
  rw [forwardPassLifted]; congr 1; ext i k j; rw [hall i k]

/-- On `forwardPassLifted net x₀`, `splitHead (liftedMap net ...)` packs the `s` network outputs. -/
theorem splitHead_liftedMap_forwardPassLifted (net : Fin s → FeedForwardNet q nDim)
    (x₀ : EuclideanSpace ℝ (Fin (nDim 0))) :
    splitHead (liftedMap net (forwardPassLifted net x₀)) =
      packNetOutputs fun i ↦ (net i).eval x₀ := by
  ext p; simp [liftedMap_ofLp, packNetOutputs_ofLp]

/-- Effective domain equivalence between the lifted composite objective and the forward-pass graph
over `XHat`. -/
theorem compositeObj_lifted_lt_top_iff (XHat : Set (EuclideanSpace ℝ (Fin (nDim 0))))
    (hHat : EuclideanSpace ℝ (Fin (s * nDim (Fin.last q))) → ℝ)
    (net : Fin s → FeedForwardNet q nDim) (x : LiftedPrimalSpace s q nDim) :
    compositeObj (liftedConstraintSet s q nDim XHat) (liftedOuter s q nDim hHat)
        (liftedMap net) x < ⊤ ↔
      liftedInput x ∈ XHat ∧ x = forwardPassLifted net (liftedInput x) := by
  have hmem := Set.ext_iff.1 (setOf_compositeObj_lt_top (liftedConstraintSet s q nDim XHat)
    (h := liftedOuter s q nDim hHat) (liftedMap net)
    (fun _ ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, charIndicator_ne_bot _ _⟩)) x
  simp only [mem_ofPred_eq, mem_liftedConstraintSet_iff, liftedOuter_apply] at hmem
  rw [hmem]; refine and_congr_right fun _ ↦ ?_; rw [← splitTail_liftedMap_eq_zero_iff]
  by_cases h0 : splitTail (liftedMap net x) = 0 <;>
    simp [h0, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

/-- On `forwardPassLifted net x₀`, the lifted composite objective equals `directInverseObj`. -/
theorem compositeObj_lifted_forwardPassLifted (XHat : Set (EuclideanSpace ℝ (Fin (nDim 0))))
    (hHat : EuclideanSpace ℝ (Fin (s * nDim (Fin.last q))) → ℝ)
    (net : Fin s → FeedForwardNet q nDim) (x₀ : EuclideanSpace ℝ (Fin (nDim 0))) :
    compositeObj (liftedConstraintSet s q nDim XHat) (liftedOuter s q nDim hHat)
        (liftedMap net) (forwardPassLifted net x₀) = directInverseObj XHat hHat net x₀ := by
  have htail : splitTail (liftedMap net (forwardPassLifted net x₀)) = 0 :=
    (splitTail_liftedMap_eq_zero_iff net _).2 (by simp [forwardPassLifted])
  have hx0 : liftedInput (forwardPassLifted net x₀) = x₀ := by simp [forwardPassLifted]
  rw [compositeObj_apply, liftedOuter_apply, htail, splitHead_liftedMap_forwardPassLifted,
    charIndicator_of_mem (Set.mem_singleton 0), add_zero, directInverseObj_apply]; congr 1
  by_cases hx : x₀ ∈ XHat <;> simp [hx, hx0]

/-- Global infimum equality between the lifted composite problem and `directInverseObj`. -/
theorem iInf_compositeObj_lifted_eq (XHat : Set (EuclideanSpace ℝ (Fin (nDim 0))))
    (hHat : EuclideanSpace ℝ (Fin (s * nDim (Fin.last q))) → ℝ)
    (net : Fin s → FeedForwardNet q nDim) :
    (⨅ x, compositeObj (liftedConstraintSet s q nDim XHat) (liftedOuter s q nDim hHat)
      (liftedMap net) x) = ⨅ x₀, directInverseObj XHat hHat net x₀ := by
  refine le_antisymm (le_iInf fun x₀ ↦ ?_) (le_iInf fun x ↦ ?_)
  · rw [← compositeObj_lifted_forwardPassLifted]; exact iInf_le _ (forwardPassLifted net x₀)
  · by_cases hlt : compositeObj (liftedConstraintSet s q nDim XHat) (liftedOuter s q nDim hHat)
        (liftedMap net) x < ⊤
    · obtain ⟨_, hx_eq⟩ := (compositeObj_lifted_lt_top_iff XHat hHat net x).1 hlt
      conv_rhs => rw [hx_eq]; rw [compositeObj_lifted_forwardPassLifted]
      exact iInf_le _ (liftedInput x)
    · rw [not_lt_top_iff.1 hlt]; exact le_top

/-- Global minimizer equivalence between the lifted composite problem and `directInverseObj` when
`XHat` is nonempty. -/
theorem isMinOn_compositeObj_lifted_iff {XHat : Set (EuclideanSpace ℝ (Fin (nDim 0)))}
    (hX : XHat.Nonempty) (hHat : EuclideanSpace ℝ (Fin (s * nDim (Fin.last q))) → ℝ)
    (net : Fin s → FeedForwardNet q nDim) (x : LiftedPrimalSpace s q nDim) :
    IsMinOn (compositeObj (liftedConstraintSet s q nDim XHat) (liftedOuter s q nDim hHat)
        (liftedMap net)) Set.univ x ↔
      x = forwardPassLifted net (liftedInput x) ∧
        IsMinOn (directInverseObj XHat hHat net) Set.univ (liftedInput x) := by
  obtain ⟨x₀', hx₀'⟩ := hX; refine ⟨fun hmin ↦ ?_, fun ⟨hx_eq, hmin₀⟩ y _ ↦ ?_⟩
  · have hlt : compositeObj (liftedConstraintSet s q nDim XHat) (liftedOuter s q nDim hHat)
        (liftedMap net) x < ⊤ := (hmin (mem_univ (forwardPassLifted net x₀'))).trans_lt
      (by rw [compositeObj_lifted_forwardPassLifted]; simp [directInverseObj, hx₀'])
    obtain ⟨_, hx_eq⟩ := (compositeObj_lifted_lt_top_iff XHat hHat net x).1 hlt
    refine ⟨hx_eq, fun y _ ↦ ?_⟩
    change directInverseObj XHat hHat net (liftedInput x) ≤ directInverseObj XHat hHat net y
    rw [← compositeObj_lifted_forwardPassLifted XHat hHat net (liftedInput x),
      ← compositeObj_lifted_forwardPassLifted XHat hHat net y, ← hx_eq]; exact hmin (mem_univ _)
  · by_cases hlt : compositeObj (liftedConstraintSet s q nDim XHat) (liftedOuter s q nDim hHat)
        (liftedMap net) y < ⊤
    · obtain ⟨_, hy_eq⟩ := (compositeObj_lifted_lt_top_iff XHat hHat net y).1 hlt
      change compositeObj _ _ _ x ≤ compositeObj _ _ _ y
      rw [hx_eq, hy_eq, compositeObj_lifted_forwardPassLifted,
        compositeObj_lifted_forwardPassLifted]; exact hmin₀ (mem_univ _)
    · change compositeObj _ _ _ x ≤ compositeObj _ _ _ y; rw [not_lt_top_iff.1 hlt]; exact le_top

/-! ### Scalar Subdifferential Chain Rule -/

/-- Every locally Lipschitz `g : ℝ → ℝ` has nonempty `innerLimitingSubdiff` at every `γ : ℝ`. -/
theorem nonempty_innerLimitingSubdiff_of_locallyLipschitz {g : ℝ → ℝ} (hg : LocallyLipschitz g)
    (γ : ℝ) : (innerLimitingSubdiff (fun t : ℝ ↦ (g t : EReal)) γ).Nonempty := by
  have hg_at := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hg γ
  have hne := hg_at.nonempty_clarkeGradSubdiff
  rwa [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hg_at, convexHull_nonempty_iff] at hne

private lemma innerLimitingSubdiff_const_eq_zero {N : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    innerLimitingSubdiff (fun _ : EuclideanSpace ℝ (Fin N) ↦ (r : EReal)) x = {0} := by
  have hlip : IsLocallyLipschitzAt (fun _ : EuclideanSpace ℝ (Fin N) ↦ r) x := by
    simpa using locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      (locallyLipschitz_inner_const (0 : EuclideanSpace ℝ (Fin N)) r) x
  have hfd : HasStrictFDerivAt (fun _ : EuclideanSpace ℝ (Fin N) ↦ r) (innerSL ℝ 0) x := by
    simpa only [map_zero] using hasStrictFDerivAt_const r x
  have hcvx : convexHull ℝ
      (innerLimitingSubdiff (fun _ : EuclideanSpace ℝ (Fin N) ↦ (r : EReal)) x) = {0} := by
    rw [← clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hlip,
      hfd.clarkeGradSubdiff_eq_singleton]
  obtain ⟨w₀, hw₀⟩ := convexHull_nonempty_iff.1 (hcvx.symm ▸ singleton_nonempty (0 : _))
  exact Subset.antisymm (fun w hw ↦ hcvx ▸ subset_convexHull ℝ _ hw)
    (singleton_subset_iff.2 ((mem_singleton_iff.1 (hcvx ▸ subset_convexHull ℝ _ hw₀)) ▸ hw₀))

private lemma mem_innerFrechetSubdiff_comp_inner_iff {N : ℕ} {g : ℝ → ℝ}
    {c u d : EuclideanSpace ℝ (Fin N)} (hc : c ≠ 0) (b : ℝ) :
    d ∈ innerFrechetSubdiff (fun x ↦ (g (⟪c, x⟫_ℝ + b) : EReal)) u ↔
      ∃ α ∈ innerFrechetSubdiff (fun t : ℝ ↦ (g t : EReal)) (⟪c, u⟫_ℝ + b), d = α • c := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc; have hc_sq : 0 < ‖c‖ ^ 2 := sq_pos_of_pos hc_pos
  refine ⟨fun hd ↦ ?_, fun ⟨α, hα, hdeq⟩ ↦ ?_⟩
  · have horth_le : ∀ w : EuclideanSpace ℝ (Fin N), ⟪c, w⟫_ℝ = 0 → ⟪d, w⟫_ℝ ≤ 0 := fun w hcw ↦
      le_of_forall_pos_le_add fun ε hε ↦ by
        rcases eq_or_ne w 0 with rfl | hw; · simp [hε.le]
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
        obtain ⟨δ, hδ, hball⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 hd).2.2
          (ε / (‖w‖ + 1)) (div_pos hε (by positivity))
        let t := δ / (2 * ‖w‖); have ht : 0 < t := div_pos hδ (by positivity)
        have htw : ‖t • w‖ = δ / 2 := by
          rw [norm_smul, Real.norm_of_nonneg ht.le]; dsimp [t]; field_simp [hw_pos.ne']
        have hb_y := hball (u + t • w) (by rw [add_sub_cancel_left, htw]; linarith)
        have hcy : ⟪c, u + t • w⟫_ℝ + b = ⟪c, u⟫_ℝ + b := by
          rw [inner_add_right, inner_smul_right, hcw, mul_zero, add_zero]
        rw [add_sub_cancel_left, hcy, EReal.toReal_coe, inner_smul_right, htw,
          EReal.coe_le_coe_iff] at hb_y
        have h2 : (ε / (‖w‖ + 1)) * (δ / 2) = t * ((ε / (‖w‖ + 1)) * ‖w‖) := by
          dsimp [t]; field_simp [hw_pos.ne']
        have h4 : (ε / (‖w‖ + 1)) * ‖w‖ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
        linarith [le_of_mul_le_mul_left
          (by linarith : t * ⟪d, w⟫_ℝ ≤ t * ((ε / (‖w‖ + 1)) * ‖w‖)) ht]
    have horth : ∀ w : EuclideanSpace ℝ (Fin N), ⟪c, w⟫_ℝ = 0 → ⟪d, w⟫_ℝ = 0 := fun w hcw ↦
      le_antisymm (horth_le w hcw) (by
        have hn := horth_le (-w) (by rw [inner_neg_right, hcw, neg_zero])
        rw [inner_neg_right] at hn; linarith)
    let α : ℝ := ⟪d, c⟫_ℝ / ‖c‖ ^ 2
    have hcw0 : ⟪c, d - α • c⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm d c]
      dsimp [α]; field_simp [hc_sq.ne']; ring
    have hd_eq : d = α • c := sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 (by
      rw [inner_sub_left, horth (d - α • c) hcw0, real_inner_smul_left, hcw0, mul_zero, sub_zero]))
    refine ⟨α, mem_innerFrechetSubdiff_iff_exists_pos.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
      fun ε hε ↦ ?_⟩, hd_eq⟩
    obtain ⟨δ, hδ, hball⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 hd).2.2
      (ε * ‖c‖) (mul_pos hε hc_pos)
    refine ⟨δ * ‖c‖, mul_pos hδ hc_pos, fun γ hγ ↦ ?_⟩
    set γ₀ := ⟪c, u⟫_ℝ + b; let y := u + ((γ - γ₀) / ‖c‖ ^ 2) • c
    have hy_sub : y - u = ((γ - γ₀) / ‖c‖ ^ 2) • c := add_sub_cancel_left _ _
    have hy_norm : ‖y - u‖ = ‖γ - γ₀‖ / ‖c‖ := by
      rw [hy_sub, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hc_sq, sq]
      field_simp [hc_pos.ne']
    have hcy : ⟪c, y⟫_ℝ + b = γ := by
      dsimp [y]; rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hc_sq.ne']; dsimp [γ₀]; ring
    have hdy : ⟪d, y - u⟫_ℝ = ⟪α, γ - γ₀⟫_ℝ := by
      rw [hd_eq, hy_sub, real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
        RCLike.inner_apply, conj_trivial]; field_simp [hc_sq.ne']
    have hb_y := hball y (by rw [hy_norm, div_lt_iff₀ hc_pos]; exact hγ)
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff] at hb_y ⊢
    rwa [hcy, hdy, hy_norm, ← mul_div_assoc, mul_div_right_comm,
      mul_div_cancel_right₀ ε hc_pos.ne'] at hb_y
  · subst hdeq; refine mem_innerFrechetSubdiff_iff_exists_pos.2 ⟨EReal.coe_ne_bot _,
      EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 hα).2.2
      (ε / ‖c‖) (div_pos hε hc_pos)
    refine ⟨δ / ‖c‖, div_pos hδ hc_pos, fun y hy ↦ ?_⟩
    have hcs : ‖(⟪c, y⟫_ℝ + b) - (⟪c, u⟫_ℝ + b)‖ ≤ ‖c‖ * ‖y - u‖ := by
      rw [show (⟪c, y⟫_ℝ + b) - (⟪c, u⟫_ℝ + b) = ⟪c, y - u⟫_ℝ by rw [inner_sub_right]; ring,
        Real.norm_eq_abs]; exact abs_real_inner_le_norm c (y - u)
    have hb_γ := hball (⟪c, y⟫_ℝ + b) (hcs.trans_lt (by rwa [lt_div_iff₀ hc_pos, mul_comm] at hy))
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff] at hb_γ ⊢
    have hin : ⟪α, (⟪c, y⟫_ℝ + b) - (⟪c, u⟫_ℝ + b)⟫_ℝ = ⟪α • c, y - u⟫_ℝ := by
      rw [RCLike.inner_apply, conj_trivial, real_inner_smul_left, inner_sub_right]; ring
    have hpen : (ε / ‖c‖) * ‖(⟪c, y⟫_ℝ + b) - (⟪c, u⟫_ℝ + b)‖ ≤ ε * ‖y - u‖ :=
      (mul_le_mul_of_nonneg_left hcs (div_pos hε hc_pos).le).trans_eq (by field_simp [hc_pos.ne'])
    linarith

/-- Mordukhovich subdifferential chain rule for `x' ↦ g(⟪c, x'⟫ + b) - ⟪e, x'⟫` on
`EuclideanSpace ℝ (Fin N)` when `g : ℝ → ℝ` is locally Lipschitz. -/
theorem innerLimitingSubdiff_comp_inner_sub {N : ℕ} {g : ℝ → ℝ} (hg : LocallyLipschitz g)
    (c e x : EuclideanSpace ℝ (Fin N)) (b : ℝ) :
    innerLimitingSubdiff
        (fun x' : EuclideanSpace ℝ (Fin N) ↦ ((g (⟪c, x'⟫_ℝ + b) - ⟪e, x'⟫_ℝ : ℝ) : EReal)) x =
      {d | ∃ α ∈ innerLimitingSubdiff (fun t : ℝ ↦ (g t : EReal)) (⟪c, x⟫_ℝ + b),
        d = α • c - e} := by
  have hcomp : innerLimitingSubdiff
      (fun x' : EuclideanSpace ℝ (Fin N) ↦ (g (⟪c, x'⟫_ℝ + b) : EReal)) x =
      {w | ∃ α ∈ innerLimitingSubdiff (fun t : ℝ ↦ (g t : EReal)) (⟪c, x⟫_ℝ + b), w = α • c} := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [inner_zero_left, zero_add, smul_zero, innerLimitingSubdiff_const_eq_zero]
      obtain ⟨α₀, hα₀⟩ := nonempty_innerLimitingSubdiff_of_locallyLipschitz hg b
      ext w; exact ⟨fun hw ↦ ⟨α₀, hα₀, hw⟩, fun ⟨_, _, hw⟩ ↦ hw⟩
    · have hc_sq : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hc)
      ext w; rw [mem_innerLimitingSubdiff_iff_exists_seq]
      simp only [EReal.toReal_coe, mem_ofPred_eq]; refine ⟨?_, ?_⟩
      · rintro ⟨_, _, uSeq, dSeq, hd_fr, hu_lim, hval_lim, hd_lim⟩
        choose αSeq hα_fr hd_eq using
          fun n ↦ (mem_innerFrechetSubdiff_comp_inner_iff hc b).1 (hd_fr n)
        let αBar : ℝ := ⟪w, c⟫_ℝ / ‖c‖ ^ 2
        have hα_lim : Tendsto αSeq atTop (𝓝 αBar) :=
          ((hd_lim.inner tendsto_const_nhds).div_const (‖c‖ ^ 2)).congr fun n ↦ by
            rw [hd_eq n, real_inner_smul_left, real_inner_self_eq_norm_sq,
              mul_div_cancel_right₀ _ hc_sq.ne']
        refine ⟨αBar, mem_innerLimitingSubdiff_iff_exists_seq.2 ⟨EReal.coe_ne_bot _,
          EReal.coe_ne_top _, fun n ↦ ⟪c, uSeq n⟫_ℝ + b, αSeq, hα_fr,
          (tendsto_const_nhds.inner hu_lim).add tendsto_const_nhds,
          by simpa only [EReal.toReal_coe] using hval_lim, hα_lim⟩,
          tendsto_nhds_unique hd_lim ((hα_lim.smul_const c).congr fun n ↦ (hd_eq n).symm)⟩
      · rintro ⟨αBar, hαBar, rfl⟩
        obtain ⟨_, _, γSeq, αSeq, hα_fr, hγ_lim, hval_lim, hα_lim⟩ :=
          mem_innerLimitingSubdiff_iff_exists_seq.1 hαBar
        let uSeq : ℕ → EuclideanSpace ℝ (Fin N) :=
          fun n ↦ x + ((γSeq n - (⟪c, x⟫_ℝ + b)) / ‖c‖ ^ 2) • c
        have hcu : ∀ n, ⟪c, uSeq n⟫_ℝ + b = γSeq n := fun n ↦ by
          dsimp [uSeq]; rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
            div_mul_cancel₀ _ hc_sq.ne']; ring
        have h0 : Tendsto (fun n ↦ (γSeq n - (⟪c, x⟫_ℝ + b)) / ‖c‖ ^ 2) atTop (𝓝 0) := by
          simpa only [sub_self, zero_div] using
            (hγ_lim.sub (tendsto_const_nhds (x := ⟪c, x⟫_ℝ + b))).div_const (‖c‖ ^ 2)
        refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, uSeq, fun n ↦ αSeq n • c, fun n ↦
          (mem_innerFrechetSubdiff_comp_inner_iff hc b).2 ⟨αSeq n, (hcu n).symm ▸ hα_fr n, rfl⟩,
          by simpa [uSeq, zero_smul] using tendsto_const_nhds.add (h0.smul_const c),
          by simpa only [EReal.toReal_coe, hcu] using hval_lim, hα_lim.smul_const c⟩
  ext d
  have hfun : (fun x' : EuclideanSpace ℝ (Fin N) ↦ ((g (⟪c, x'⟫_ℝ + b) - ⟪e, x'⟫_ℝ : ℝ) : EReal)) =
      fun x' ↦ (g (⟪c, x'⟫_ℝ + b) : EReal) + ((-⟪e, x'⟫_ℝ : ℝ) : EReal) := by
    ext x'; rw [← EReal.coe_add, sub_eq_add_neg]
  have hfd : ∀ y : EuclideanSpace ℝ (Fin N), HasFDerivAt (fun x' ↦ -⟪e, x'⟫_ℝ) (-innerSL ℝ e) y :=
    fun y ↦ (-innerSL ℝ e).hasFDerivAt
  have hfderiv_eq : fderiv ℝ (fun x' : EuclideanSpace ℝ (Fin N) ↦ -⟪e, x'⟫_ℝ) =
      fun _ ↦ -innerSL ℝ e := funext fun y ↦ (hfd y).fderiv
  rw [hfun, mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt (hfd x)
    (Eventually.of_forall fun y ↦ (hfd y).differentiableAt)
    (by rw [hfderiv_eq]; exact continuousAt_const),
    sub_neg_eq_add, ← map_add, ← mem_innerLimitingSubdiff_iff, hcomp]
  exact exists_congr fun α ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ eq_sub_of_add_eq h, fun h ↦ by rw [h, sub_add_cancel]⟩

/-- When `g : ℝ → ℝ` is locally Lipschitz and epi-regular at `⟪c, x⟫ + b`, the convex hull of
`innerLimitingSubdiff` of `x' ↦ g(⟪c, x'⟫ + b) - ⟪e, x'⟫` equals the subdifferential itself. -/
theorem convexHull_innerLimitingSubdiff_comp_inner_sub {N : ℕ} {g : ℝ → ℝ}
    (hg : LocallyLipschitz g) (c e x : EuclideanSpace ℝ (Fin N)) (b : ℝ)
    (hreg : IsEpiRegularAt (fun t : ℝ ↦ (g t : EReal)) (⟪c, x⟫_ℝ + b)) :
    convexHull ℝ (innerLimitingSubdiff
      (fun x' : EuclideanSpace ℝ (Fin N) ↦ ((g (⟪c, x'⟫_ℝ + b) - ⟪e, x'⟫_ℝ : ℝ) : EReal)) x) =
      {d | ∃ α ∈ innerLimitingSubdiff (fun t : ℝ ↦ (g t : EReal)) (⟪c, x⟫_ℝ + b),
        d = α • c - e} := by
  rw [innerLimitingSubdiff_comp_inner_sub hg c e x b]
  refine Convex.convexHull_eq ?_
  rintro _ ⟨α₁, hα₁, rfl⟩ _ ⟨α₂, hα₂, rfl⟩ t₁ t₂ ht₁ ht₂ ht
  refine ⟨t₁ • α₁ + t₂ • α₂, hreg.convex_innerLimitingSubdiff hα₁ hα₂ ht₁ ht₂ ht, ?_⟩
  simp only [smul_eq_mul, add_smul, mul_smul, smul_sub]
  rw [show t₁ • (α₁ • c) - t₁ • e + (t₂ • (α₂ • c) - t₂ • e) =
    (t₁ • (α₁ • c) + t₂ • (α₂ • c)) - (t₁ + t₂) • e by rw [add_smul]; abel, ht, one_smul]

end LiftedDefs

end LiftedFormulation

end Papers.arxiv_2201_05250
