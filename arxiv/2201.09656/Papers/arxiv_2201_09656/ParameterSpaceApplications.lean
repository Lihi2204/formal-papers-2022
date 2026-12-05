module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian geometry approach to Deep Neural Networks I. Theoretical foundations",
   arXiv:2201.09656 (v1), https://arxiv.org/abs/2201.09656. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.RiemannianMetric.SingularMetric
public import PaperLib.Geometry.RiemannianMetric.SingularPseudoDist
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2201_09656.ChainFramework
public import Papers.arxiv_2201_09656.LevelCurveApplications
public import Papers.arxiv_2201_09656.NonSubmersionCounterexample
public import Papers.arxiv_2201_09656.QuotientGeometry
public import Papers.arxiv_2201_09656.SmoothLayer

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Papers.arxiv_2201_09656.SingularExamples
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Weight–Bias Parameter-Space Chains and Equivalence Classes

This module formalizes Section 5.3 (*Exploring the space of weights and biases without changing the
output*, `\label{subsec:exploring_weights}`) of Alessandro Benfenati and Alessio Marta, *A
singular Riemannian geometry approach to Deep Neural Networks I. Theoretical foundations*
(`arXiv:2201.09656v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.09656».weightBiasChain`,
  `Papers.«arxiv-2201.09656».weightBiasChain_networkMap_apply`,
  `Papers.«arxiv-2201.09656».weightBiasChain_indistinguishable_of_firstLayer_const`: general
  parameter-space chain $\Omega_1 \to M_1 \to \cdots \to M_n$ fixing the input $p \in M_0$ and
  invariance of the network output along paths in weight–bias equivalence classes.
* `Papers.«arxiv-2201.09656».paramSoftplusNet`,
  `Papers.«arxiv-2201.09656».paramSoftplusNet_hasFullRank`,
  `Papers.«arxiv-2201.09656».paramSoftplusNet_satisfiesAssumption2`,
  `Papers.«arxiv-2201.09656».paramSoftplusNet_isSubmersion_networkMap`,
  `Papers.«arxiv-2201.09656».paramSoftplusNet_networkMap_apply`: worked $3$-parameter softplus
  network over $\Omega_1 = \mathbb{R}^3$.
* `Papers.«arxiv-2201.09656».mem_paramSoftplusNet_nullSubspace_iff`,
  `Papers.«arxiv-2201.09656».paramSoftplusNet_nullSubspace_eq`,
  `Papers.«arxiv-2201.09656».paramSoftplusNet_cauchy_unique`,
  `Papers.«arxiv-2201.09656».paramSoftplusNet_equivClass_eq`: exact two-dimensional null
  plane $\ker g^{(0)}_w$, unique parameter-space null-curve solutions, and affine hyperplane
  characterization of each weight–bias equivalence class.

## Source correspondence

* Section 5.3 (`\label{subsec:exploring_weights}`, `Manuscript.tex` lines 892–992):
  `weightBiasChain`, `weightBiasChain_networkMap_apply`,
  `weightBiasChain_indistinguishable_of_firstLayer_const`, `paramSoftplusNet`,
  `paramSoftplusNet_hasFullRank`, `paramSoftplusNet_satisfiesAssumption2`,
  `paramSoftplusNet_isSubmersion_networkMap`, `paramSoftplusNet_layer0_apply`,
  `paramSoftplusNet_networkMap_apply`, `mem_paramSoftplusNet_nullSubspace_iff`,
  `paramSoftplusNet_nullSubspace_eq`, `paramSoftplusNet_cauchy_unique`,
  `paramSoftplusNet_equivClass_eq`.
-/

public noncomputable section

open Bundle Filter Function Manifold Set Topology
open scoped ContDiff ENNReal Manifold Matrix Topology

namespace Papers.arxiv_2201_09656

/-! ### Weight–Bias Parameter-Space Chains and 3-Parameter Softplus Example (Section 5.3) -/

/-- Parameter-space manifold chain
$\Omega_1 \xrightarrow{\Lambda_1(p, \cdot)} M_1 \to \cdots \to M_n$
obtained by fixing the input point $p \in M_0$ and viewing the first layer as a smooth map from a
parameter manifold $\Omega_1$ into $M_1$, followed by a fixed tail chain `tail`. -/
@[expose] def weightBiasChain.{u} {m dΩ : ℕ} {M₀ : Type*} (p : M₀)
    (Ω₁ : Type u) [instTop : TopologicalSpace Ω₁]
    [instCharted : ChartedSpace (EuclideanSpace ℝ (Fin dΩ)) Ω₁]
    [instMan : IsManifold (eucModel dΩ) ∞ Ω₁] [instT2 : T2Space Ω₁]
    [instSC : SecondCountableTopology Ω₁] [instConn : ConnectedSpace Ω₁]
    (tail : ManifoldChain.{u} m) (firstLayer : M₀ → Ω₁ → tail.manifold 0)
    (hfirst : ContMDiff (eucModel dΩ) (eucModel (tail.dim 0)) ∞ (firstLayer p)) :
    ManifoldChain (m + 1) where
  dim
    | ⟨0, _⟩ => dΩ
    | ⟨k + 1, h⟩ => tail.dim ⟨k, Nat.lt_of_succ_lt_succ h⟩
  manifold
    | ⟨0, _⟩ => Ω₁
    | ⟨k + 1, h⟩ => tail.manifold ⟨k, Nat.lt_of_succ_lt_succ h⟩
  topologicalSpace
    | ⟨0, _⟩ => instTop
    | ⟨k + 1, h⟩ => tail.topologicalSpace ⟨k, Nat.lt_of_succ_lt_succ h⟩
  chartedSpace
    | ⟨0, _⟩ => instCharted
    | ⟨k + 1, h⟩ => tail.chartedSpace ⟨k, Nat.lt_of_succ_lt_succ h⟩
  isManifold
    | ⟨0, _⟩ => instMan
    | ⟨k + 1, h⟩ => tail.isManifold ⟨k, Nat.lt_of_succ_lt_succ h⟩
  t2Space
    | ⟨0, _⟩ => instT2
    | ⟨k + 1, h⟩ => tail.t2Space ⟨k, Nat.lt_of_succ_lt_succ h⟩
  secondCountable
    | ⟨0, _⟩ => instSC
    | ⟨k + 1, h⟩ => tail.secondCountable ⟨k, Nat.lt_of_succ_lt_succ h⟩
  connectedSpace
    | ⟨0, _⟩ => instConn
    | ⟨k + 1, h⟩ => tail.connectedSpace ⟨k, Nat.lt_of_succ_lt_succ h⟩
  layer
    | ⟨0, _⟩ => firstLayer p
    | ⟨k + 1, h⟩ => tail.layer ⟨k, Nat.lt_of_succ_lt_succ h⟩
  contMDiff_layer
    | ⟨0, _⟩ => hfirst
    | ⟨k + 1, h⟩ => tail.contMDiff_layer ⟨k, Nat.lt_of_succ_lt_succ h⟩
  outputMetric := tail.outputMetric

private theorem weightBiasChain_transitionMap_one.{u} {m dΩ : ℕ} {M₀ : Type*} (p : M₀)
    (Ω₁ : Type u) [TopologicalSpace Ω₁] [ChartedSpace (EuclideanSpace ℝ (Fin dΩ)) Ω₁]
    [IsManifold (eucModel dΩ) ∞ Ω₁] [T2Space Ω₁] [SecondCountableTopology Ω₁] [ConnectedSpace Ω₁]
    (tail : ManifoldChain.{u} m) (firstLayer : M₀ → Ω₁ → tail.manifold 0)
    (hfirst : ContMDiff (eucModel dΩ) (eucModel (tail.dim 0)) ∞ (firstLayer p))
    (j : Fin (m + 1)) :
    (weightBiasChain p Ω₁ tail firstLayer hfirst).transitionMap
        (1 : Fin (m + 2)) j.succ (Fin.succ_le_succ_iff.mpr (Fin.zero_le j)) =
      tail.transitionMap (0 : Fin (m + 1)) j (Fin.zero_le j) := by
  let C := weightBiasChain p Ω₁ tail firstLayer hfirst
  induction j using Fin.induction with
  | zero =>
    change C.transitionMap 1 1 _ = tail.transitionMap 0 0 _
    rw [C.transitionMap_self, tail.transitionMap_self]
    rfl
  | succ k ih =>
    have hle1 : (1 : Fin (m + 2)) ≤ k.succ.castSucc :=
      Fin.succ_le_succ_iff.mpr (Fin.zero_le k.castSucc)
    have hle2 : k.succ.castSucc ≤ k.succ.succ := Fin.castSucc_le_succ k.succ
    have hle3 : (0 : Fin (m + 1)) ≤ k.castSucc := Fin.zero_le k.castSucc
    have hle4 : k.castSucc ≤ k.succ := Fin.castSucc_le_succ k
    funext x
    have hC := C.transitionMap_comp_apply hle1 hle2 x
    have hT := tail.transitionMap_comp_apply hle3 hle4 x
    rw [C.transitionMap_succ k.succ] at hC
    rw [tail.transitionMap_succ k] at hT
    exact hC.symm.trans ((congrArg (tail.layer k) (congrFun ih x)).trans hT)

/-- The network map of `weightBiasChain` factors as `tail.networkMap ∘ firstLayer p`. -/
theorem weightBiasChain_networkMap_apply.{u} {m dΩ : ℕ} {M₀ : Type*} (p : M₀)
    (Ω₁ : Type u) [TopologicalSpace Ω₁] [ChartedSpace (EuclideanSpace ℝ (Fin dΩ)) Ω₁]
    [IsManifold (eucModel dΩ) ∞ Ω₁] [T2Space Ω₁] [SecondCountableTopology Ω₁] [ConnectedSpace Ω₁]
    (tail : ManifoldChain.{u} m) (firstLayer : M₀ → Ω₁ → tail.manifold 0)
    (hfirst : ContMDiff (eucModel dΩ) (eucModel (tail.dim 0)) ∞ (firstLayer p)) (w : Ω₁) :
    (weightBiasChain p Ω₁ tail firstLayer hfirst).networkMap w =
      tail.networkMap (firstLayer p w) := by
  let C := weightBiasChain p Ω₁ tail firstLayer hfirst
  have h01 : (0 : Fin (m + 2)) ≤ 1 := Fin.zero_le 1
  have h1last : (1 : Fin (m + 2)) ≤ (Fin.last m).succ :=
    Fin.succ_le_succ_iff.mpr (Fin.zero_le (Fin.last m))
  rw [ManifoldChain.networkMap_def, tail.networkMap_def]
  have hcomp := C.transitionMap_comp_apply h01 h1last w
  change C.transitionMap 1 (Fin.last m).succ h1last
      (C.transitionMap (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).succ _ w) =
    C.transitionMap 0 (Fin.last m).succ (Fin.zero_le _) w at hcomp
  rw [C.transitionMap_succ (0 : Fin (m + 1))] at hcomp
  have hlayer0 : C.layer (0 : Fin (m + 1)) w = firstLayer p w := rfl
  rw [hlayer0] at hcomp
  have htail := congrFun
    (weightBiasChain_transitionMap_one p Ω₁ tail firstLayer hfirst (Fin.last m))
    (firstLayer p w)
  exact hcomp.symm.trans htail

/-- Weight–bias equivalence in `weightBiasChain`: any two parameter configurations joined by a
$C^1$ path keeping `firstLayer p` constant lie in the same metric equivalence class and yield the
same network output. -/
theorem weightBiasChain_indistinguishable_of_firstLayer_const.{u} {m dΩ : ℕ} {M₀ : Type*}
    (p : M₀) (Ω₁ : Type u) [TopologicalSpace Ω₁] [ChartedSpace (EuclideanSpace ℝ (Fin dΩ)) Ω₁]
    [IsManifold (eucModel dΩ) ∞ Ω₁] [T2Space Ω₁] [SecondCountableTopology Ω₁] [ConnectedSpace Ω₁]
    (tail : ManifoldChain.{u} m) (firstLayer : M₀ → Ω₁ → tail.manifold 0)
    (hfirst : ContMDiff (eucModel dΩ) (eucModel (tail.dim 0)) ∞ (firstLayer p))
    {w₀ w₁ : Ω₁} {γ : ℝ → Ω₁} (hγ : ContMDiffOn 𝓘(ℝ) (eucModel dΩ) 1 γ (Icc 0 1))
    (h0 : γ 0 = w₀) (h1 : γ 1 = w₁)
    (hconst : ∀ s ∈ Icc (0 : ℝ) 1, firstLayer p (γ s) = firstLayer p w₀) :
    (weightBiasChain p Ω₁ tail firstLayer hfirst).indistinguishable 0 w₀ w₁ ∧
      (weightBiasChain p Ω₁ tail firstLayer hfirst).networkMap w₀ =
        (weightBiasChain p Ω₁ tail firstLayer hfirst).networkMap w₁ := by
  let C := weightBiasChain p Ω₁ tail firstLayer hfirst
  have hind : C.indistinguishable 0 w₀ w₁ := by
    refine C.indistinguishable_of_contMDiffOn_tailMap_const 0 hγ h0 h1 (fun s hs ↦ ?_)
    have htm (z : Ω₁) : C.tailMap 0 z = C.networkMap z := congrFun C.tailMap_zero z
    rw [htm (γ s), htm w₀, weightBiasChain_networkMap_apply,
      weightBiasChain_networkMap_apply, hconst s hs]
  exact ⟨hind, C.networkMap_eq_of_indistinguishable hind⟩

/-- Worked $3$-parameter softplus network of Section 5.3 over the parameter manifold
$\Omega_1 = \mathbb{R}^3$ with coordinates $(a, b, d)$ representing weights $A^{(1)} = (a\ b)$
and bias $b^{(1)} = (d)$ evaluated at a fixed input $x_0 \in \mathbb{R}^2$, followed by a second
softplus layer with weight $A^{(2)} = (c)$ and bias $b^{(2)} = 0$. -/
@[expose] def paramSoftplusNet (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    SmoothNeuralNetwork 2 where
  two_le := le_rfl
  dim i := match i.1 with | 0 => 3 | 1 => 1 | _ => 1
  inputOpen := univOpen 3
  inputNonempty := instNonemptyUnivOpen 3
  inputConnected := instConnectedUnivOpen 3
  layer
    | ⟨0, _⟩ => feedforwardSoftplusLayer (Matrix.of ![![x₀ 0, x₀ 1, 1]])
    | ⟨1, _⟩ => feedforwardSoftplusLayer (Matrix.of ![![c]])

/-- `paramSoftplusNet x₀ c` has full-rank weight matrices whenever $c \ne 0$. -/
theorem paramSoftplusNet_hasFullRank (x₀ : EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : c ≠ 0) :
    (paramSoftplusNet x₀ c).HasFullRank := by
  rw [SmoothNeuralNetwork.hasFullRank_iff]
  intro i
  fin_cases i
  · change (feedforwardSoftplusLayer (Matrix.of ![![x₀ 0, x₀ 1, 1]])).HasFullRank
    rw [SmoothLayer.hasFullRank_iff_surjective _ (by decide)]
    refine fun y ↦ ⟨![0, 0, y 0], ?_⟩
    ext k; fin_cases k
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change (feedforwardSoftplusLayer (Matrix.of ![![c]])).HasFullRank
    rw [SmoothLayer.hasFullRank_iff_surjective _ (by decide)]
    refine fun y ↦ ⟨![y 0 / c], ?_⟩
    ext k; fin_cases k
    simp [Matrix.mulVec, dotProduct, mul_div_cancel₀ _ hc]

/-- `paramSoftplusNet x₀ c` satisfies Assumption 2 whenever $c \ne 0$. -/
theorem paramSoftplusNet_satisfiesAssumption2 (x₀ : EuclideanSpace ℝ (Fin 2)) {c : ℝ}
    (hc : c ≠ 0) : (paramSoftplusNet x₀ c).toManifoldChain.SatisfiesAssumption2 :=
  (paramSoftplusNet x₀ c).satisfiesAssumption2_of_hasFullRank
    (paramSoftplusNet_hasFullRank x₀ hc)

/-- When $c \ne 0$, the composite parameter-to-output map $\mathcal{N} : \Omega_1 \to M_2$ of
`paramSoftplusNet x₀ c` is a smooth submersion. -/
theorem paramSoftplusNet_isSubmersion_networkMap (x₀ : EuclideanSpace ℝ (Fin 2)) {c : ℝ}
    (hc : c ≠ 0) :
    Manifold.IsSubmersion
      (eucModel ((paramSoftplusNet x₀ c).toManifoldChain.dim 0))
      (eucModel ((paramSoftplusNet x₀ c).toManifoldChain.dim (Fin.last 2))) ∞
      (paramSoftplusNet x₀ c).toManifoldChain.networkMap := by
  let C := (paramSoftplusNet x₀ c).toManifoldChain
  have hnet : C.networkMap = C.layer 1 ∘ C.layer 0 := by
    rw [ManifoldChain.networkMap_def]
    change C.transitionMap (0 : Fin 3) (2 : Fin 3) (by decide) = _
    rw [← C.transitionMap_comp (i := (0 : Fin 3)) (j := (1 : Fin 3)) (k := (2 : Fin 3))
      (by decide) (by decide)]
    exact congrArg₂ (· ∘ ·) (C.transitionMap_succ 1) (C.transitionMap_succ 0)
  have hrk := (SmoothNeuralNetwork.hasFullRank_iff _).mp (paramSoftplusNet_hasFullRank x₀ hc)
  have hsub0 : Manifold.IsSubmersion (eucModel (C.dim (0 : Fin 2).castSucc))
      (eucModel (C.dim (0 : Fin 2).succ)) ∞ (C.layer 0) := by
    change Manifold.IsSubmersion (eucModel ((paramSoftplusNet x₀ c).dim (0 : Fin 2).castSucc))
      (eucModel ((paramSoftplusNet x₀ c).dim (0 : Fin 2).succ)) ∞
      ((paramSoftplusNet x₀ c).layerMap 0)
    rw [show (paramSoftplusNet x₀ c).layerMap 0 =
        ((paramSoftplusNet x₀ c).layer 0).evalOn ((paramSoftplusNet x₀ c).openSet 0) from
      funext ((paramSoftplusNet x₀ c).layerMap_apply 0)]
    exact ((paramSoftplusNet x₀ c).layer 0).isSubmersion_evalOn_of_hasFullRank _
      (by change (1 : ℕ) ≤ 3; norm_num) (hrk 0)
  have hsub1 : Manifold.IsSubmersion (eucModel (C.dim (1 : Fin 2).castSucc))
      (eucModel (C.dim (1 : Fin 2).succ)) ∞ (C.layer 1) := by
    change Manifold.IsSubmersion (eucModel ((paramSoftplusNet x₀ c).dim (1 : Fin 2).castSucc))
      (eucModel ((paramSoftplusNet x₀ c).dim (1 : Fin 2).succ)) ∞
      ((paramSoftplusNet x₀ c).layerMap 1)
    rw [show (paramSoftplusNet x₀ c).layerMap 1 =
        ((paramSoftplusNet x₀ c).layer 1).evalOn ((paramSoftplusNet x₀ c).openSet 1) from
      funext ((paramSoftplusNet x₀ c).layerMap_apply 1)]
    exact ((paramSoftplusNet x₀ c).layer 1).isSubmersion_evalOn_of_hasFullRank _ le_rfl (hrk 1)
  rw [hnet]
  exact isSubmersion_eucModel_comp hsub1 hsub0

private theorem paramSoftplusNet_networkMap_factor (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (w : (paramSoftplusNet x₀ c).toManifoldChain.manifold 0) :
    (paramSoftplusNet x₀ c).toManifoldChain.networkMap w =
      (paramSoftplusNet x₀ c).toManifoldChain.layer 1
        ((paramSoftplusNet x₀ c).toManifoldChain.layer 0 w) := by
  let C := (paramSoftplusNet x₀ c).toManifoldChain
  rw [ManifoldChain.networkMap_def]
  change C.transitionMap (0 : Fin 3) (2 : Fin 3) (by decide) w = _
  rw [← C.transitionMap_comp_apply (i := (0 : Fin 3)) (j := (1 : Fin 3)) (k := (2 : Fin 3))
    (by decide) (by decide)]
  exact (congrArg _ (congrFun (C.transitionMap_succ 0) w)).trans
    (congrFun (C.transitionMap_succ 1) (C.layer 0 w))

/-- Exact formula for the first-layer output $\Lambda_1\{A^{(1)}, b^{(1)}\}(x_0)$ of
`paramSoftplusNet x₀ c`. -/
theorem paramSoftplusNet_layer0_apply (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (w : (paramSoftplusNet x₀ c).toManifoldChain.manifold 0) :
    ((paramSoftplusNet x₀ c).toManifoldChain.layer 0 w).1 (0 : Fin 1) =
      softplus (w.1 (0 : Fin 3) * x₀ 0 + w.1 (1 : Fin 3) * x₀ 1 + w.1 (2 : Fin 3)) := by
  let C := (paramSoftplusNet x₀ c).toManifoldChain
  let w₃ : univOpen 3 := w
  let hid : openPositiveOrthant 1 := C.layer 0 w
  have hev : hid = (feedforwardSoftplusLayer (Matrix.of ![![x₀ 0, x₀ 1, 1]])).eval w₃.1 :=
    ((paramSoftplusNet x₀ c).layerMap_apply 0 w).trans
      (((paramSoftplusNet x₀ c).layer 0).evalOn_apply _ w)
  change hid.1 0 = _
  rw [hev, feedforwardSoftplusLayer_eval_coord]
  simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one]
  congr 1
  change x₀ 0 * w₃.1 0 + x₀ 1 * w₃.1 1 + 1 * w₃.1 2 = _
  ring

/-- Exact output formula for `paramSoftplusNet x₀ c` as a function of the first-layer parameters
$(a, b, d) \in \Omega_1 = \mathbb{R}^3$:
$\mathcal{N}(a, b, d) = \ln(1 + \exp(c \ln(1 + \exp(a x_{0,0} + b x_{0,1} + d))))
= \ln(1 + (1 + \exp(a x_{0,0} + b x_{0,1} + d))^c)$. -/
theorem paramSoftplusNet_networkMap_apply (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (w : (paramSoftplusNet x₀ c).toManifoldChain.manifold 0) :
    ((paramSoftplusNet x₀ c).toManifoldChain.networkMap w).1 (0 : Fin 1) =
        Real.log (1 + Real.exp (c * Real.log (1 +
          Real.exp (w.1 (0 : Fin 3) * x₀ 0 + w.1 (1 : Fin 3) * x₀ 1 + w.1 (2 : Fin 3))))) ∧
      ((paramSoftplusNet x₀ c).toManifoldChain.networkMap w).1 (0 : Fin 1) =
        Real.log (1 + (1 + Real.exp
          (w.1 (0 : Fin 3) * x₀ 0 + w.1 (1 : Fin 3) * x₀ 1 + w.1 (2 : Fin 3))) ^ c) := by
  let C := (paramSoftplusNet x₀ c).toManifoldChain
  let hid : openPositiveOrthant 1 := C.layer 0 w
  let out : openPositiveOrthant 1 := C.layer 1 (C.layer 0 w)
  have hnet := paramSoftplusNet_networkMap_factor x₀ c w
  have hl0 := paramSoftplusNet_layer0_apply x₀ c w
  have hl1 : out.1 0 = softplus (c * hid.1 0) := by
    have hev : out = (feedforwardSoftplusLayer (Matrix.of ![![c]])).eval hid.1 :=
      ((paramSoftplusNet x₀ c).layerMap_apply 1 (C.layer 0 w)).trans
        (((paramSoftplusNet x₀ c).layer 1).evalOn_apply _ (C.layer 0 w))
    rw [hev, feedforwardSoftplusLayer_eval_coord]
    simp
  have hfirst : (C.networkMap w).1 (0 : Fin 1) =
      Real.log (1 + Real.exp (c * Real.log (1 +
        Real.exp (w.1 (0 : Fin 3) * x₀ 0 + w.1 (1 : Fin 3) * x₀ 1 + w.1 (2 : Fin 3))))) := by
    rw [hnet]
    change out.1 0 = _
    rw [hl1]
    change softplus (c * (C.layer 0 w).1 (0 : Fin 1)) = _
    rw [hl0, softplus_def, softplus_def]
  refine ⟨hfirst, ?_⟩
  rw [hfirst, mul_comm c _, ← Real.rpow_def_of_pos (by positivity)]

private def paramLayer1Euc (x₀ : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 1) :=
  ((feedforwardSoftplusLayer (Matrix.of ![![x₀ 0, x₀ 1, 1]])).eval w).1

private def paramLayer2Euc (c : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  ((feedforwardSoftplusLayer (Matrix.of ![![c]])).eval y).1

private theorem contMDiff_paramLayer1Euc (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ContMDiff (eucModel 3) (eucModel 1) ((∞ : ℕ∞ω) + 1) (paramLayer1Euc x₀) :=
  contMDiff_subtype_val.comp
    (feedforwardSoftplusLayer (Matrix.of ![![x₀ 0, x₀ 1, 1]])).contMDiff_eval

private theorem contMDiff_paramLayer2Euc (c : ℝ) :
    ContMDiff (eucModel 1) (eucModel 1) ((∞ : ℕ∞ω) + 1) (paramLayer2Euc c) :=
  contMDiff_subtype_val.comp (feedforwardSoftplusLayer (Matrix.of ![![c]])).contMDiff_eval

private theorem paramSoftplus_pullback_eq_twoStep (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    ((paramSoftplusNet x₀ c).toManifoldChain.pullbackMetric 0).pullback
        (univOpenDiffeomorph 3) ((univOpenDiffeomorph 3).contMDiff.of_le (by simp)) =
      (canonicalEuclideanSingularMetric 1).pullback
        (paramLayer2Euc c ∘ paramLayer1Euc x₀)
        ((contMDiff_paramLayer2Euc c).comp (contMDiff_paramLayer1Euc x₀)) := by
  let C := (paramSoftplusNet x₀ c).toManifoldChain
  let f₀ : EuclideanSpace ℝ (Fin 3) → C.manifold 0 := univOpenDiffeomorph 3
  let f₁ : C.manifold (Fin.last 2) → EuclideanSpace ℝ (Fin 1) := Subtype.val
  have hf₀ : ContMDiff (eucModel 3) (eucModel (C.dim 0)) ((∞ : ℕ∞ω) + 1) f₀ :=
    (univOpenDiffeomorph 3).contMDiff.of_le (by simp)
  have hcomp : f₁ ∘ C.networkMap ∘ f₀ = paramLayer2Euc c ∘ paramLayer1Euc x₀ := by
    funext w
    have hnet := paramSoftplusNet_networkMap_factor x₀ c (f₀ w)
    have hev0 : (C.layer 0 (f₀ w) : openPositiveOrthant 1) =
        (feedforwardSoftplusLayer (Matrix.of ![![x₀ 0, x₀ 1, 1]])).eval w := by
      refine (((paramSoftplusNet x₀ c).layerMap_apply 0 (f₀ w)).trans
        (((paramSoftplusNet x₀ c).layer 0).evalOn_apply _ (f₀ w))).trans ?_
      change (feedforwardSoftplusLayer (Matrix.of ![![x₀ 0, x₀ 1, 1]])).eval
          (univOpenDiffeomorph 3 w : EuclideanSpace ℝ (Fin 3)) = _
      rw [univOpenDiffeomorph_coe_apply]
    have hev1 : (C.layer 1 (C.layer 0 (f₀ w)) : openPositiveOrthant 1) =
        (feedforwardSoftplusLayer (Matrix.of ![![c]])).eval
          (C.layer 0 (f₀ w) : openPositiveOrthant 1).1 :=
      ((paramSoftplusNet x₀ c).layerMap_apply 1 _).trans
        (((paramSoftplusNet x₀ c).layer 1).evalOn_apply _ _)
    change (C.networkMap (f₀ w)).1 = paramLayer2Euc c (paramLayer1Euc x₀ w)
    rw [hnet]
    change (C.layer 1 (C.layer 0 (f₀ w)) : openPositiveOrthant 1).1 = _
    rw [hev1, hev0]
    rfl
  ext w v u
  have hlhs : (((C.pullbackMetric 0).pullback (univOpenDiffeomorph 3)
      ((univOpenDiffeomorph 3).contMDiff.of_le (by simp))).form w) v u =
      (C.pullbackMetric 0).form (f₀ w)
        (mfderiv (eucModel 3) (eucModel (C.dim 0)) f₀ w v)
        (mfderiv (eucModel 3) (eucModel (C.dim 0)) f₀ w u) := by
    change (((C.pullbackMetric 0).pullback f₀ hf₀).form w) v u = _
    exact Manifold.SingularRiemannianMetric.pullback_form (C.pullbackMetric 0) f₀ hf₀ w v u
  rw [hlhs, Manifold.SingularRiemannianMetric.pullback_form, C.pullbackMetric_form, C.tailMap_zero]
  have hinner : (opensEuclideanMetric (openPositiveOrthant 1)).inner (C.networkMap (f₀ w))
      (mfderiv (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last 2))) C.networkMap (f₀ w)
        (mfderiv (eucModel 3) (eucModel (C.dim 0)) f₀ w v))
      (mfderiv (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last 2))) C.networkMap (f₀ w)
        (mfderiv (eucModel 3) (eucModel (C.dim 0)) f₀ w u)) =
      (euclideanRiemannianMetric 1).inner (f₁ (C.networkMap (f₀ w)))
        (mfderiv (eucModel (C.dim (Fin.last 2))) (eucModel 1) f₁ (C.networkMap (f₀ w))
          (mfderiv (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last 2))) C.networkMap (f₀ w)
            (mfderiv (eucModel 3) (eucModel (C.dim 0)) f₀ w v)))
        (mfderiv (eucModel (C.dim (Fin.last 2))) (eucModel 1) f₁ (C.networkMap (f₀ w))
          (mfderiv (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last 2))) C.networkMap (f₀ w)
            (mfderiv (eucModel 3) (eucModel (C.dim 0)) f₀ w u))) :=
    opensEuclideanMetric_inner (openPositiveOrthant 1) (C.networkMap (f₀ w)) _ _
  change (opensEuclideanMetric (openPositiveOrthant 1)).inner (C.networkMap (f₀ w)) _ _ =
    (canonicalEuclideanSingularMetric 1).form _ _ _
  rw [hinner, canonicalEuclideanSingularMetric_form, euclideanRiemannianMetric_inner]
  have hmd1' : MDifferentiableAt (eucModel 1) (eucModel 1)
      (Subtype.val : openPositiveOrthant 1 → EuclideanSpace ℝ (Fin 1))
      (C.networkMap (f₀ w)) :=
    (contMDiff_subtype_val (U := openPositiveOrthant 1) (n := ∞)).mdifferentiableAt (by simp)
  have hmd1 : MDifferentiableAt (eucModel (C.dim (Fin.last 2))) (eucModel 1) f₁
      (C.networkMap (f₀ w)) := hmd1'
  have hmd2 : MDifferentiableAt (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last 2)))
      C.networkMap (f₀ w) :=
    C.contMDiff_networkMap.mdifferentiableAt (by simp)
  have hmd3 : MDifferentiableAt (eucModel 3) (eucModel (C.dim 0)) f₀ w :=
    hf₀.mdifferentiableAt (by simp)
  have hdiff : ∀ z : TangentSpace (eucModel 3) w,
      NormedSpace.fromTangentSpace (f₁ (C.networkMap (f₀ w)))
        (mfderiv (eucModel (C.dim (Fin.last 2))) (eucModel 1) f₁ (C.networkMap (f₀ w))
          (mfderiv (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last 2))) C.networkMap (f₀ w)
            (mfderiv (eucModel 3) (eucModel (C.dim 0)) f₀ w z))) =
        NormedSpace.fromTangentSpace ((paramLayer2Euc c ∘ paramLayer1Euc x₀) w)
          (mfderiv (eucModel 3) (eucModel 1) (paramLayer2Euc c ∘ paramLayer1Euc x₀) w z) := by
    intro z
    rw [← mfderiv_comp_apply (f₀ w) hmd1 hmd2,
      ← mfderiv_comp_apply w (hmd1.comp (f₀ w) hmd2) hmd3,
      mfderiv_eq_fderiv, mfderiv_eq_fderiv]
    exact congrArg (fun g ↦ fderiv ℝ g w z) hcomp
  rw [hdiff v, hdiff u]

/-- Membership criterion for the null subspace of `paramSoftplusNet x₀ c` on $\mathbb{R}^3$
(pulled back via `univOpenDiffeomorph 3`) when $c \ne 0$: a tangent vector $u \in \mathbb{R}^3$
lies in $\ker g^{(0)}_w$ if and only if $x_{0,0} u_0 + x_{0,1} u_1 + u_2 = 0$. -/
theorem mem_paramSoftplusNet_nullSubspace_iff (x₀ : EuclideanSpace ℝ (Fin 2)) {c : ℝ}
    (hc : c ≠ 0) (w : EuclideanSpace ℝ (Fin 3)) (v : TangentSpace (eucModel 3) w) :
    let g₀ := ((paramSoftplusNet x₀ c).toManifoldChain.pullbackMetric 0).pullback
      (univOpenDiffeomorph 3) ((univOpenDiffeomorph 3).contMDiff.of_le (by simp))
    v ∈ g₀.nullSubspace w ↔
      x₀ 0 * NormedSpace.fromTangentSpace w v 0 +
        x₀ 1 * NormedSpace.fromTangentSpace w v 1 +
        NormedSpace.fromTangentSpace w v 2 = 0 := by
  intro g₀
  dsimp only [g₀]
  rw [paramSoftplus_pullback_eq_twoStep,
    (canonicalEuclideanSingularMetric 1).mem_nullSubspace_pullback_iff
      (isPosDef_canonicalEuclideanSingularMetric 1)]
  let u := NormedSpace.fromTangentSpace w v
  have hdiff1 : DifferentiableAt ℝ (paramLayer1Euc x₀) w :=
    (contMDiff_paramLayer1Euc x₀).contDiff.differentiable (by simp) w
  have hdiff2 : DifferentiableAt ℝ (paramLayer2Euc c) (paramLayer1Euc x₀ w) :=
    (contMDiff_paramLayer2Euc c).contDiff.differentiable (by simp) (paramLayer1Euc x₀ w)
  have hmf : mfderiv (eucModel 3) (eucModel 1) (paramLayer2Euc c ∘ paramLayer1Euc x₀) w v =
      fderiv ℝ (paramLayer2Euc c) (paramLayer1Euc x₀ w) (fderiv ℝ (paramLayer1Euc x₀) w u) := by
    rw [mfderiv_eq_fderiv, fderiv_comp w hdiff2 hdiff1, ContinuousLinearMap.comp_apply]
    rfl
  rw [hmf]
  have hf1 : fderiv ℝ (paramLayer1Euc x₀) w u 0 =
      Real.sigmoid (w 0 * x₀ 0 + w 1 * x₀ 1 + w 2) * (x₀ 0 * u 0 + x₀ 1 * u 1 + u 2) := by
    change fderiv ℝ (fun z ↦ ((feedforwardSoftplusLayer _).eval z).1) w u (0 : Fin 1) = _
    rw [fderiv_feedforwardSoftplusLayer]
    simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_fin_one]
    dsimp [Matrix.vecHead, Matrix.vecTail]
    congr 1
    · congr 1; ring
    · ring
  have hf2 : fderiv ℝ (paramLayer2Euc c) (paramLayer1Euc x₀ w)
        (fderiv ℝ (paramLayer1Euc x₀) w u) 0 =
      Real.sigmoid (c * paramLayer1Euc x₀ w 0) * (c * fderiv ℝ (paramLayer1Euc x₀) w u 0) := by
    change fderiv ℝ (fun z ↦ ((feedforwardSoftplusLayer _).eval z).1)
      (paramLayer1Euc x₀ w) _ (0 : Fin 1) = _
    rw [fderiv_feedforwardSoftplusLayer]
    simp only [Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_fin_one]
  have hcoeff_ne :
      Real.sigmoid (c * paramLayer1Euc x₀ w 0) * c *
        Real.sigmoid (w 0 * x₀ 0 + w 1 * x₀ 1 + w 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Real.sigmoid_pos _).ne' hc) (Real.sigmoid_pos _).ne'
  constructor
  · intro hz
    have hz' : fderiv ℝ (paramLayer2Euc c) (paramLayer1Euc x₀ w)
        (fderiv ℝ (paramLayer1Euc x₀) w u) = (0 : EuclideanSpace ℝ (Fin 1)) := hz
    have h0 : fderiv ℝ (paramLayer2Euc c) (paramLayer1Euc x₀ w)
        (fderiv ℝ (paramLayer1Euc x₀) w u) 0 = 0 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hz'
    rw [hf2, hf1] at h0
    have hmul : (Real.sigmoid (c * paramLayer1Euc x₀ w 0) * c *
        Real.sigmoid (w 0 * x₀ 0 + w 1 * x₀ 1 + w 2)) *
        (x₀ 0 * u 0 + x₀ 1 * u 1 + u 2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hcoeff_ne
  · intro hlin
    change fderiv ℝ (paramLayer2Euc c) (paramLayer1Euc x₀ w)
      (fderiv ℝ (paramLayer1Euc x₀) w u) = (0 : EuclideanSpace ℝ (Fin 1))
    ext i; fin_cases i
    change fderiv ℝ (paramLayer2Euc c) (paramLayer1Euc x₀ w)
      (fderiv ℝ (paramLayer1Euc x₀) w u) 0 = 0
    rw [hf2, hf1, hlin]
    ring

/-- When $x_{0,0} \ne 0$ and $c \ne 0$, the null subspace $\ker g^{(0)}_w$ of
`paramSoftplusNet x₀ c` on $\mathbb{R}^3$ (pulled back via `univOpenDiffeomorph 3`) is the
two-dimensional plane
$\{(-\alpha x_{0,1} / x_{0,0} - \beta / x_{0,0}, \alpha, \beta)^T \mid \alpha, \beta \in
\mathbb{R}\}$. -/
theorem paramSoftplusNet_nullSubspace_eq (x₀ : EuclideanSpace ℝ (Fin 2)) {c : ℝ}
    (hc : c ≠ 0) (hx₀ : x₀ 0 ≠ 0) (w : EuclideanSpace ℝ (Fin 3)) :
    let g₀ := ((paramSoftplusNet x₀ c).toManifoldChain.pullbackMetric 0).pullback
      (univOpenDiffeomorph 3) ((univOpenDiffeomorph 3).contMDiff.of_le (by simp))
    (g₀.nullSubspace w).map (NormedSpace.fromTangentSpace w).toLinearMap =
      Submodule.span ℝ {WithLp.toLp 2 ![-(x₀ 1 / x₀ 0), 1, 0],
        WithLp.toLp 2 ![-(1 / x₀ 0), 0, 1]} ∧
    (((g₀.nullSubspace w).map (NormedSpace.fromTangentSpace w).toLinearMap :
          Submodule ℝ (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) =
      {u | ∃ α β : ℝ, u = WithLp.toLp 2 ![-α * (x₀ 1 / x₀ 0) - β / x₀ 0, α, β]} := by
  intro g₀
  have hmem_iff : ∀ u : EuclideanSpace ℝ (Fin 3),
      u ∈ (g₀.nullSubspace w).map (NormedSpace.fromTangentSpace w).toLinearMap ↔
        x₀ 0 * u 0 + x₀ 1 * u 1 + u 2 = 0 := fun u ↦ by
    rw [Submodule.mem_map]
    refine ⟨?_, fun hlin ↦ ⟨(NormedSpace.fromTangentSpace w).symm u, ?_,
      (NormedSpace.fromTangentSpace w).apply_symm_apply u⟩⟩
    · rintro ⟨v, hv, rfl⟩
      exact (mem_paramSoftplusNet_nullSubspace_iff x₀ hc w v).mp hv
    · exact (mem_paramSoftplusNet_nullSubspace_iff x₀ hc w
        ((NormedSpace.fromTangentSpace w).symm u)).mpr
        (by simpa [(NormedSpace.fromTangentSpace w).apply_symm_apply u] using hlin)
  have hparam_iff : ∀ u : EuclideanSpace ℝ (Fin 3),
      (x₀ 0 * u 0 + x₀ 1 * u 1 + u 2 = 0) ↔
        ∃ α β : ℝ, u = WithLp.toLp 2 ![-α * (x₀ 1 / x₀ 0) - β / x₀ 0, α, β] := by
    intro u; constructor
    · intro hlin
      refine ⟨u 1, u 2, ?_⟩
      ext i; fin_cases i
      · change u 0 = -u 1 * (x₀ 1 / x₀ 0) - u 2 / x₀ 0
        exact mul_left_cancel₀ hx₀ (by field_simp [hx₀]; linarith)
      · rfl
      · rfl
    · rintro ⟨α, β, rfl⟩
      change x₀ 0 * (-α * (x₀ 1 / x₀ 0) - β / x₀ 0) + x₀ 1 * α + β = 0
      field_simp [hx₀]; ring
  have hsub : (g₀.nullSubspace w).map (NormedSpace.fromTangentSpace w).toLinearMap =
      Submodule.span ℝ {WithLp.toLp 2 ![-(x₀ 1 / x₀ 0), 1, 0],
        WithLp.toLp 2 ![-(1 / x₀ 0), 0, 1]} := by
    ext u
    rw [hmem_iff, hparam_iff, Submodule.mem_span_pair]
    constructor
    · rintro ⟨α, β, rfl⟩
      refine ⟨α, β, ?_⟩
      ext i; fin_cases i
      · dsimp; ring
      · simp
      · simp
    · rintro ⟨α, β, rfl⟩
      refine ⟨α, β, ?_⟩
      ext i; fin_cases i
      · dsimp; ring
      · simp
      · simp
  refine ⟨hsub, ?_⟩
  ext u
  rw [SetLike.mem_coe, hmem_iff, hparam_iff]
  rfl

/-- Unique solution of the parameter-space null-curve Cauchy problem for `paramSoftplusNet x₀ c`:
$\gamma(t) = (-(\alpha x_{0,1} / x_{0,0} + \beta / x_{0,0}) t + a, \alpha t + b, \beta t + d)^T$,
having zero pseudolength and preserving both the first-layer output $\Lambda_1$ and the full network
output $\mathcal{N}$ for all $t \in \mathbb{R}$. -/
theorem paramSoftplusNet_cauchy_unique (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (hx₀ : x₀ 0 ≠ 0) (a b d α β : ℝ) :
    let v : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![-α * (x₀ 1 / x₀ 0) - β / x₀ 0, α, β]
    let γ₀ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      WithLp.toLp 2 ![-(α * x₀ 1 / x₀ 0 + β / x₀ 0) * t + a, α * t + b, β * t + d]
    let γM : ℝ → (paramSoftplusNet x₀ c).toManifoldChain.manifold 0 :=
      fun t ↦ (⟨γ₀ t, trivial⟩ : univOpen 3)
    let w₀ : (paramSoftplusNet x₀ c).toManifoldChain.manifold 0 :=
      (⟨WithLp.toLp 2 ![a, b, d], trivial⟩ : univOpen 3)
    (∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), γ 0 = WithLp.toLp 2 ![a, b, d] →
        (∀ t, HasDerivAt γ v t) → ∀ t, γ t = γ₀ t) ∧
      (γ₀ 0 = WithLp.toLp 2 ![a, b, d] ∧ ∀ t, HasDerivAt γ₀ v t) ∧
      (∀ t, mfderiv 𝓘(ℝ) (eucModel ((paramSoftplusNet x₀ c).toManifoldChain.dim 0)) γM t 1 ∈
        ((paramSoftplusNet x₀ c).toManifoldChain.pullbackMetric 0).nullSubspace (γM t)) ∧
      (paramSoftplusNet x₀ c).toManifoldChain.pseudoLength 0 γM = 0 ∧
      (∀ t, (paramSoftplusNet x₀ c).toManifoldChain.layer 0 (γM t) =
        (paramSoftplusNet x₀ c).toManifoldChain.layer 0 w₀) ∧
      (∀ t, (paramSoftplusNet x₀ c).toManifoldChain.networkMap (γM t) =
        (paramSoftplusNet x₀ c).toManifoldChain.networkMap w₀) ∧
      (∀ t, γM t ∈ (paramSoftplusNet x₀ c).toManifoldChain.equivClass 0 w₀) := by
  intro v γ₀ γM w₀
  let C := (paramSoftplusNet x₀ c).toManifoldChain
  have hlin_γ0 : ∀ t : ℝ, γ₀ t = WithLp.toLp 2 ![a, b, d] + t • v := fun t ↦ by
    ext i; fin_cases i <;> simp [γ₀, v] <;> ring
  have huniq : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), γ 0 = WithLp.toLp 2 ![a, b, d] →
      (∀ t, HasDerivAt γ v t) → ∀ t, γ t = γ₀ t := fun γ h0 hd t ↦
    (cauchy_const_vel_unique h0 hd t).trans (hlin_γ0 t).symm
  have hex : γ₀ 0 = WithLp.toLp 2 ![a, b, d] ∧ ∀ t, HasDerivAt γ₀ v t := by
    refine ⟨by ext i; fin_cases i <;> simp [γ₀], fun t ↦ ?_⟩
    rw [show γ₀ = fun s : ℝ ↦ WithLp.toLp 2 ![a, b, d] + s • v from funext hlin_γ0]
    simpa using ((hasDerivAt_id t).smul_const v).const_add (WithLp.toLp 2 ![a, b, d])
  have hγM_contDiff : ContMDiff 𝓘(ℝ) (eucModel (C.dim 0)) ∞ γM := by
    change ContMDiff 𝓘(ℝ) (eucModel 3) ∞ (fun t ↦ (⟨γ₀ t, trivial⟩ : univOpen 3))
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (univOpen 3), contMDiff_iff_contDiff,
      show γ₀ = fun s : ℝ ↦ WithLp.toLp 2 ![a, b, d] + s • v from funext hlin_γ0]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have haff_inv : ∀ t : ℝ, γ₀ t 0 * x₀ 0 + γ₀ t 1 * x₀ 1 + γ₀ t 2 = a * x₀ 0 + b * x₀ 1 + d := by
    intro t
    change (-(α * x₀ 1 / x₀ 0 + β / x₀ 0) * t + a) * x₀ 0 + (α * t + b) * x₀ 1 + (β * t + d) =
      a * x₀ 0 + b * x₀ 1 + d
    field_simp [hx₀]; ring
  have hconst_l0 : ∀ t : ℝ, C.layer 0 (γM t) = C.layer 0 w₀ := fun t ↦ by
    apply Subtype.ext; ext i; fin_cases i
    change (C.layer 0 (γM t)).1 (0 : Fin 1) = (C.layer 0 w₀).1 (0 : Fin 1)
    rw [paramSoftplusNet_layer0_apply, paramSoftplusNet_layer0_apply]
    change softplus (γ₀ t 0 * x₀ 0 + γ₀ t 1 * x₀ 1 + γ₀ t 2) =
      softplus (a * x₀ 0 + b * x₀ 1 + d)
    rw [haff_inv t]
  have hconst_net : ∀ t : ℝ, C.networkMap (γM t) = C.networkMap w₀ := fun t ↦ by
    rw [paramSoftplusNet_networkMap_factor, paramSoftplusNet_networkMap_factor, hconst_l0 t]
  have hnull : ∀ t : ℝ, mfderiv 𝓘(ℝ) (eucModel (C.dim 0)) γM t 1 ∈
      (C.pullbackMetric 0).nullSubspace (γM t) := fun t ↦ by
    rw [C.mem_nullSubspace_pullbackMetric_iff, C.tailMap_zero,
      ← mfderiv_comp_apply t (C.contMDiff_networkMap.mdifferentiableAt (by simp))
        (hγM_contDiff.mdifferentiableAt (by simp))]
    rw [show C.networkMap ∘ γM = fun _ : ℝ ↦ C.networkMap w₀ from funext hconst_net, mfderiv_const]
    rfl
  have hlen : C.pseudoLength 0 γM = 0 := by
    refine C.pseudoLength_eq_zero_of_tailMap_const 0 (a := C.networkMap w₀)
      (TauCeti.Manifold.IsPiecewiseContMDiffOn.of_contMDiffOn zero_lt_one
        (hγM_contDiff.of_le (by simp)).contMDiffOn) (fun s _ ↦ ?_)
    rw [C.tailMap_zero]; exact hconst_net s
  have hmem : ∀ t : ℝ, γM t ∈ C.equivClass 0 w₀ := fun t ↦ by
    rw [C.mem_equivClass_iff]
    let η : ℝ → C.manifold 0 := fun s ↦ γM (s * t)
    have hη : ContMDiffOn 𝓘(ℝ) (eucModel (C.dim 0)) 1 η (Icc 0 1) :=
      ((hγM_contDiff.of_le (by simp)).comp (contDiff_id.mul contDiff_const).contMDiff).contMDiffOn
    refine C.indistinguishable_of_contMDiffOn_tailMap_const 0 hη ?_ ?_ (fun s _ ↦ ?_)
    · apply Subtype.ext; ext i; fin_cases i <;> simp [η, γM, γ₀, w₀]
    · simp [η]
    · simp only [C.tailMap_zero, η]; rw [hconst_net (s * t)]
  exact ⟨huniq, hex, hnull, hlen, hconst_l0, hconst_net, hmem⟩

/-- Full characterization of the parameter-space equivalence class $[w_0]_0 \subset \Omega_1$
for `paramSoftplusNet x₀ c` when $c \ne 0$: it equals the affine hyperplane
$\{(a', b', d') \in \mathbb{R}^3 \mid a' x_{0,0} + b' x_{0,1} + d' =
a_0 x_{0,0} + b_0 x_{0,1} + d_0\}$. -/
theorem paramSoftplusNet_equivClass_eq (x₀ : EuclideanSpace ℝ (Fin 2)) {c : ℝ}
    (hc : c ≠ 0) (w₀ : (paramSoftplusNet x₀ c).toManifoldChain.manifold 0) :
    (paramSoftplusNet x₀ c).toManifoldChain.equivClass 0 w₀ =
      {w | w.1 (0 : Fin 3) * x₀ 0 + w.1 (1 : Fin 3) * x₀ 1 + w.1 (2 : Fin 3) =
        w₀.1 (0 : Fin 3) * x₀ 0 + w₀.1 (1 : Fin 3) * x₀ 1 + w₀.1 (2 : Fin 3)} := by
  let C := (paramSoftplusNet x₀ c).toManifoldChain
  ext w; rw [C.mem_equivClass_iff]; constructor
  · intro hind
    have hnet := C.networkMap_eq_of_indistinguishable hind
    have hcoord : (C.networkMap w₀).1 (0 : Fin 1) = (C.networkMap w).1 (0 : Fin 1) :=
      congrArg (fun z : openPositiveOrthant 1 ↦ z.1 0) hnet
    rw [(paramSoftplusNet_networkMap_apply x₀ c w₀).1,
      (paramSoftplusNet_networkMap_apply x₀ c w).1] at hcoord
    have h1 := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity)) hcoord
    have h2 := Real.exp_injective (add_left_cancel h1)
    have h3 := mul_left_cancel₀ hc h2
    have h4 := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity)) h3
    exact (Real.exp_injective (add_left_cancel h4)).symm
  · intro hlin
    let γ : ℝ → C.manifold 0 := fun s ↦ (⟨(1 - s) • w₀.1 + s • w.1, trivial⟩ : univOpen 3)
    have hγ : ContMDiffOn 𝓘(ℝ) (eucModel (C.dim 0)) 1 γ (Icc 0 1) := by
      change ContMDiffOn 𝓘(ℝ) (eucModel 3) 1
        (fun s ↦ (⟨(1 - s) • (w₀.1 : EuclideanSpace ℝ (Fin 3)) + s • w.1, trivial⟩ : univOpen 3))
        (Icc 0 1)
      rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff (univOpen 3)]
      exact ((contDiff_const.sub contDiff_id).smul contDiff_const |>.add
        (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn
    refine C.indistinguishable_of_contMDiffOn_tailMap_const 0 hγ ?_ ?_ (fun s _ ↦ ?_)
    · apply Subtype.ext; ext i; fin_cases i <;> simp [γ]
    · apply Subtype.ext; ext i; fin_cases i <;> simp [γ]
    · simp only [C.tailMap_zero]
      apply Subtype.ext; ext i; fin_cases i
      change (C.networkMap (γ s)).1 (0 : Fin 1) = (C.networkMap w₀).1 (0 : Fin 1)
      rw [(paramSoftplusNet_networkMap_apply x₀ c (γ s)).1,
        (paramSoftplusNet_networkMap_apply x₀ c w₀).1]
      refine congrArg (fun t ↦ Real.log (1 + Real.exp (c * Real.log (1 + Real.exp t)))) ?_
      change ((1 - s) * w₀.1 (0 : Fin 3) + s * w.1 (0 : Fin 3)) * x₀ 0 +
          ((1 - s) * w₀.1 (1 : Fin 3) + s * w.1 (1 : Fin 3)) * x₀ 1 +
          ((1 - s) * w₀.1 (2 : Fin 3) + s * w.1 (2 : Fin 3)) =
        w₀.1 (0 : Fin 3) * x₀ 0 + w₀.1 (1 : Fin 3) * x₀ 1 + w₀.1 (2 : Fin 3)
      change w.1 (0 : Fin 3) * x₀ 0 + w.1 (1 : Fin 3) * x₀ 1 + w.1 (2 : Fin 3) =
        w₀.1 (0 : Fin 3) * x₀ 0 + w₀.1 (1 : Fin 3) * x₀ 1 + w₀.1 (2 : Fin 3) at hlin
      linear_combination s * hlin

end Papers.arxiv_2201_09656
end
