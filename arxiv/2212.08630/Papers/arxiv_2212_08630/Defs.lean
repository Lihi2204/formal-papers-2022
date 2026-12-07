module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Brauer's Group
   Equivariant Neural Networks", arXiv:2212.08630 (v2), https://arxiv.org/abs/2212.08630.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Batteries.Data.Fin.Fold
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.ClassicalGroups.Orthogonal
public import TauCeti.RepresentationTheory.ClassicalGroups.Symplectic
public import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Form
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Foundational Definitions for Brauer's Group Equivariant Neural Networks

This module formalizes the foundational definitions of group-equivariant and group-invariant
maps, group-equivariant neural networks, the classical groups $O(n)$, $SO(n)$, and $Sp(2m)$ with
their invariant bilinear forms, and tensor-power representations from Sections 3–5 of Edward
Pearce-Crump, *"Brauer's Group Equivariant Neural Networks"* (`arXiv:2212.08630v2`).

## Main declarations

* `Papers.arxiv_2212_08630.IsEquivariantMap`, `Papers.arxiv_2212_08630.IsInvariantMap`:
  general $G$-equivariant and $G$-invariant maps between representations, together with bridges to
  `Representation.IntertwiningMap`, `homLinearSubmodule`, and `endSubalgebra`.
* `Papers.arxiv_2212_08630.pointwiseActivation`, `Papers.arxiv_2212_08630.EquivariantLayer`,
  `Papers.arxiv_2212_08630.EquivariantNeuralNetwork`: $L$-layer $G$-equivariant neural networks
  with pointwise basis activations, layer/network equivariance, trivial-output invariance, and a
  concrete two-layer $O(n)$-equivariant nonlinear witness `exampleOrthogonalTwoLayerNet`.
* `Papers.arxiv_2212_08630.symplecticEpsilon`, `Papers.arxiv_2212_08630.skewProduct`,
  `Papers.arxiv_2212_08630.skewProductBilinForm`: symplectic sign matrix $\epsilon_{i,j}$ and
  skew-symmetric bilinear form $\langle x, y \rangle$, related to `Matrix.J` and
  `TauCeti.stdSymplecticBilinForm` by a global minus sign and characterizing
  `Matrix.symplecticGroup (Fin m) ℝ`.
* `Papers.arxiv_2212_08630.orthogonalTensorRep`,
  `Papers.arxiv_2212_08630.stdSpecialOrthogonalRep`,
  `Papers.arxiv_2212_08630.specialOrthogonalTensorRep`,
  `Papers.arxiv_2212_08630.symplecticTensorRep`,
  `Papers.arxiv_2212_08630.symplecticTensorBilinForm`: tensor-power representations and induced
  nondegenerate invariant bilinear forms for $O(n)$, $SO(n)$, and $Sp(2m)$, plus the $l = 0$
  linear-invariant identification `intertwiningMapTensorPowerZeroEquiv`.

## Source correspondence

* Section 3 (Definitions 3.1–3.3, Eqs. (2)–(5), Remarks 3.4–3.5) of `arXiv:2212.08630v2`:
  `IsEquivariantMap`, `endSubalgebra`, `IsInvariantMap`, `EquivariantLayer`,
  `EquivariantNeuralNetwork`, `EquivariantNeuralNetwork.isEquivariantMap_eval`,
  `EquivariantNeuralNetwork.isInvariantMap_of_equiv_trivial`.
* Section 4 (Eqs. (6)–(14)) of `arXiv:2212.08630v2`:
  `mem_orthogonalGroup_iff_dotProduct`,
  `mem_specialOrthogonalGroup_iff_orthogonal_and_specialLinear`,
  `symplecticEpsilon`, `skewProduct`, `mem_symplecticGroup_iff_skewProduct`.
* Section 5 (Eqs. (15)–(17), Remark 5.1) of `arXiv:2212.08630v2`:
  `orthogonalTensorRep`, `specialOrthogonalTensorRep`, `symplecticTensorRep`,
  `orthogonalTensorBilinForm`, `symplecticTensorBilinForm`, `intertwiningMapTensorPowerZeroEquiv`.
-/

public section

namespace Papers.arxiv_2212_08630

open Matrix Module
open scoped TensorProduct

universe u v

/-! ### Section 3: Group Equivariant Neural Networks -/

section Equivariance

variable {k G U V W : Type*} [CommRing k] [Monoid G]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A (not necessarily linear) map `φ : V → W` between `k`-linear representations `(V, ρV)` and
`(W, ρW)` of `G` is `$G$-equivariant` if `φ (ρV g v) = ρW g (φ v)` for all `g : G` and `v : V`. -/
def IsEquivariantMap (ρV : Representation k G V) (ρW : Representation k G W) (φ : V → W) : Prop :=
  ∀ (g : G) (v : V), φ (ρV g v) = ρW g (φ v)

theorem isEquivariantMap_def (ρV : Representation k G V) (ρW : Representation k G W) (φ : V → W) :
    IsEquivariantMap ρV ρW φ = ∀ (g : G) (v : V), φ (ρV g v) = ρW g (φ v) := by rfl

@[simp, grind =]
theorem isEquivariantMap_iff {ρV : Representation k G V} {ρW : Representation k G W} {φ : V → W} :
    IsEquivariantMap ρV ρW φ ↔ ∀ (g : G) (v : V), φ (ρV g v) = ρW g (φ v) := by rfl

/-- The identity map on `(V, ρV)` is `$G$-equivariant`. -/
theorem IsEquivariantMap.id (ρV : Representation k G V) :
    IsEquivariantMap ρV ρV (_root_.id : V → V) := by intro _ _; rfl

/-- The composition of two `$G$-equivariant` maps is `$G$-equivariant`. -/
theorem IsEquivariantMap.comp {ρU : Representation k G U} {ρV : Representation k G V}
    {ρW : Representation k G W} {ψ : V → W} {φ : U → V}
    (hψ : IsEquivariantMap ρV ρW ψ) (hφ : IsEquivariantMap ρU ρV φ) :
    IsEquivariantMap ρU ρW (ψ ∘ φ) := by
  intro g u; simp only [Function.comp_apply, hφ g u, hψ g (φ u)]

/-- Every linear intertwining map in `Representation.IntertwiningMap ρV ρW` is `$G$-equivariant`. -/
theorem isEquivariantMap_coe_intertwiningMap {ρV : Representation k G V}
    {ρW : Representation k G W} (f : Representation.IntertwiningMap ρV ρW) :
    IsEquivariantMap ρV ρW f := by
  intro g v; exact Representation.IntertwiningMap.isIntertwining ρV ρW f g v

/-- A `k`-linear map `φ : V →ₗ[k] W` lifts to `Representation.IntertwiningMap ρV ρW` if and only if
it is `$G$-equivariant`. -/
theorem exists_intertwiningMap_iff_isEquivariantMap {ρV : Representation k G V}
    {ρW : Representation k G W} (φ : V →ₗ[k] W) :
    (∃ f : Representation.IntertwiningMap ρV ρW, f.toLinearMap = φ) ↔
      IsEquivariantMap ρV ρW φ := by
  refine ⟨?_, fun hφ ↦ ⟨φ.intertwiningMap_of_isIntertwiningMap ρV ρW hφ, rfl⟩⟩
  rintro ⟨f, rfl⟩ g v
  exact Representation.IntertwiningMap.isIntertwining ρV ρW f g v

/-- The `k`-submodule `Hom_G(V, W) ≤ (V →ₗ[k] W)` of linear `$G$-equivariant` maps. -/
def homLinearSubmodule (ρV : Representation k G V) (ρW : Representation k G W) :
    Submodule k (V →ₗ[k] W) where
  carrier := { φ : V →ₗ[k] W | IsEquivariantMap ρV ρW φ }
  add_mem' {φ ψ} hφ hψ g v := by
    change IsEquivariantMap ρV ρW φ at hφ
    change IsEquivariantMap ρV ρW ψ at hψ
    simp [hφ g v, hψ g v]
  zero_mem' g v := by simp
  smul_mem' c {φ} hφ g v := by
    change IsEquivariantMap ρV ρW φ at hφ
    simp [hφ g v]

theorem homLinearSubmodule_def (ρV : Representation k G V) (ρW : Representation k G W) :
    (homLinearSubmodule ρV ρW : Set (V →ₗ[k] W)) =
      { φ : V →ₗ[k] W | IsEquivariantMap ρV ρW φ } := by rfl

@[simp]
theorem mem_homLinearSubmodule_iff {ρV : Representation k G V} {ρW : Representation k G W}
    {φ : V →ₗ[k] W} :
    φ ∈ homLinearSubmodule ρV ρW ↔ IsEquivariantMap ρV ρW φ := by rfl

/-- Canonical `k`-linear isomorphism between `Representation.IntertwiningMap ρV ρW` and the
submodule `homLinearSubmodule ρV ρW` of `(V →ₗ[k] W)`. -/
def intertwiningMapLinearEquivHomSubmodule (ρV : Representation k G V)
    (ρW : Representation k G W) :
    Representation.IntertwiningMap ρV ρW ≃ₗ[k] homLinearSubmodule ρV ρW where
  toFun f := ⟨f.toLinearMap, isEquivariantMap_coe_intertwiningMap f⟩
  invFun φ := φ.1.intertwiningMap_of_isIntertwiningMap ρV ρW φ.2
  left_inv f := by ext v; rfl
  right_inv φ := by ext v; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_intertwiningMapLinearEquivHomSubmodule_apply {ρV : Representation k G V}
    {ρW : Representation k G W} (f : Representation.IntertwiningMap ρV ρW) :
    ((intertwiningMapLinearEquivHomSubmodule ρV ρW f : homLinearSubmodule ρV ρW) : V →ₗ[k] W) =
      f.toLinearMap := by rfl

/-- The `k`-subalgebra `End_G(V) ≤ Module.End k V` of linear `$G$-equivariant` endomorphisms. -/
def endSubalgebra (ρV : Representation k G V) : Subalgebra k (Module.End k V) where
  carrier := { φ : Module.End k V | IsEquivariantMap ρV ρV φ }
  mul_mem' {φ ψ} hφ hψ g v := by
    change IsEquivariantMap ρV ρV φ at hφ
    change IsEquivariantMap ρV ρV ψ at hψ
    simp [hψ g v, hφ g (ψ v)]
  one_mem' g v := rfl
  add_mem' {φ ψ} hφ hψ g v := by
    change IsEquivariantMap ρV ρV φ at hφ
    change IsEquivariantMap ρV ρV ψ at hψ
    simp [hφ g v, hψ g v]
  zero_mem' g v := by simp
  algebraMap_mem' r g v := by simp [Module.algebraMap_end_apply]

theorem endSubalgebra_def (ρV : Representation k G V) :
    (endSubalgebra ρV : Set (Module.End k V)) =
      { φ : Module.End k V | IsEquivariantMap ρV ρV φ } := by rfl

@[simp]
theorem mem_endSubalgebra_iff {ρV : Representation k G V} {φ : Module.End k V} :
    φ ∈ endSubalgebra ρV ↔ IsEquivariantMap ρV ρV φ := by rfl

/-- Canonical `k`-algebra isomorphism between `Representation.IntertwiningMap ρV ρV` and the
subalgebra `endSubalgebra ρV` of `Module.End k V`. -/
def intertwiningMapAlgEquivEndSubalgebra (ρV : Representation k G V) :
    Representation.IntertwiningMap ρV ρV ≃ₐ[k] endSubalgebra ρV where
  toFun f := ⟨f.toLinearMap, isEquivariantMap_coe_intertwiningMap f⟩
  invFun φ := φ.1.intertwiningMap_of_isIntertwiningMap ρV ρV φ.2
  left_inv f := by ext v; rfl
  right_inv φ := by ext v; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem coe_intertwiningMapAlgEquivEndSubalgebra_apply {ρV : Representation k G V}
    (f : Representation.IntertwiningMap ρV ρV) :
    ((intertwiningMapAlgEquivEndSubalgebra ρV f : endSubalgebra ρV) : Module.End k V) =
      f.toLinearMap := by rfl

/-- A scalar-valued map `φ : V → k` is `$G$-invariant` if it is `$G$-equivariant` into the
one-dimensional trivial representation `(k, Representation.trivial k G k)`. -/
def IsInvariantMap (ρV : Representation k G V) (φ : V → k) : Prop :=
  IsEquivariantMap ρV (Representation.trivial k G k) φ

theorem isInvariantMap_def (ρV : Representation k G V) (φ : V → k) :
    IsInvariantMap ρV φ = IsEquivariantMap ρV (Representation.trivial k G k) φ := by rfl

@[simp, grind =]
theorem isInvariantMap_iff {ρV : Representation k G V} {φ : V → k} :
    IsInvariantMap ρV φ ↔ ∀ (g : G) (v : V), φ (ρV g v) = φ v := by
  simp [IsInvariantMap]

end Equivariance

section NeuralNetworks

/-- Pointwise application of a scalar activation `σ₀ : k → k` with respect to a finite basis
`b : Module.Basis ι k W`, mapping `∑ i, c_i b_i` to `∑ i, σ₀(c_i) b_i`. -/
noncomputable def pointwiseActivation {k ι W : Type*} [CommRing k] [Finite ι]
    [AddCommGroup W] [Module k W] (b : Module.Basis ι k W) (σ₀ : k → k) (w : W) : W :=
  b.equivFun.symm (fun i ↦ σ₀ (b.repr w i))

theorem pointwiseActivation_def {k ι W : Type*} [CommRing k] [Finite ι]
    [AddCommGroup W] [Module k W] (b : Module.Basis ι k W) (σ₀ : k → k) (w : W) :
    pointwiseActivation b σ₀ w = b.equivFun.symm (fun i ↦ σ₀ (b.repr w i)) := by rfl

@[simp]
theorem repr_pointwiseActivation {k ι W : Type*} [CommRing k] [Finite ι]
    [AddCommGroup W] [Module k W] (b : Module.Basis ι k W) (σ₀ : k → k) (w : W) (i : ι) :
    b.repr (pointwiseActivation b σ₀ w) i = σ₀ (b.repr w i) := by
  rw [pointwiseActivation_def]
  change b.equivFun (b.equivFun.symm (fun j ↦ σ₀ (b.repr w j))) i = σ₀ (b.repr w i)
  simp

/-- Single `$G$-equivariant` neural network layer `f_l = σ_l ∘ φ_l : (V, ρV) → (W, ρW)`, bundling
a linear `$G$-equivariant` map `φ_l`, a finite basis of `W`, and a scalar activation whose
induced pointwise map `σ_l` is `$G$-equivariant`. -/
structure EquivariantLayer {G V W : Type*} [Monoid G] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (ρV : Representation ℝ G V) (ρW : Representation ℝ G W)
    (ι : Type*) [Finite ι] where
  /-- The learnable linear `$G$-equivariant` transformation `φ_l`. -/
  linearMap : Representation.IntertwiningMap ρV ρW
  /-- Chosen finite basis of the output space `W` on which the activation acts coordinatewise. -/
  basis : Module.Basis ι ℝ W
  /-- Fixed scalar activation function applied coordinatewise in `basis`. -/
  scalarActivation : ℝ → ℝ
  /-- `$G$-equivariance` of the induced coordinatewise activation map `σ_l`. -/
  activation_equivariant : IsEquivariantMap ρW ρW (pointwiseActivation basis scalarActivation)

namespace EquivariantLayer

variable {G V W : Type*} [Monoid G] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] {ρV : Representation ℝ G V} {ρW : Representation ℝ G W}
  {ι : Type*} [Finite ι]

/-- The vector-valued coordinatewise activation map `σ_l : W → W` of an `EquivariantLayer`. -/
noncomputable def activation (layer : EquivariantLayer ρV ρW ι) : W → W :=
  pointwiseActivation layer.basis layer.scalarActivation

theorem activation_def (layer : EquivariantLayer ρV ρW ι) :
    layer.activation = pointwiseActivation layer.basis layer.scalarActivation := by rfl

@[simp]
theorem activation_apply (layer : EquivariantLayer ρV ρW ι) (w : W) :
    layer.activation w = pointwiseActivation layer.basis layer.scalarActivation w := by rfl

/-- The layer map `f_l = σ_l ∘ φ_l : V → W` of an `EquivariantLayer`. -/
noncomputable def eval (layer : EquivariantLayer ρV ρW ι) (v : V) : W :=
  layer.activation (layer.linearMap v)

theorem eval_def (layer : EquivariantLayer ρV ρW ι) :
    layer.eval = layer.activation ∘ layer.linearMap := by rfl

@[simp]
theorem eval_apply (layer : EquivariantLayer ρV ρW ι) (v : V) :
    layer.eval v =
      pointwiseActivation layer.basis layer.scalarActivation (layer.linearMap v) := by rfl

/-- Every `EquivariantLayer` evaluates to a `$G$-equivariant` map `(V, ρV) → (W, ρW)`. -/
theorem isEquivariantMap_eval (layer : EquivariantLayer ρV ρW ι) :
    IsEquivariantMap ρV ρW layer.eval :=
  layer.activation_equivariant.comp (isEquivariantMap_coe_intertwiningMap layer.linearMap)

/-- An `EquivariantLayer` whose codomain is the trivial representation evaluates to a
`$G$-invariant` map. -/
theorem isInvariantMap_eval
    (layer : EquivariantLayer ρV (Representation.trivial ℝ G ℝ) ι) :
    IsInvariantMap ρV layer.eval := by
  rw [isInvariantMap_def]
  exact layer.isEquivariantMap_eval

end EquivariantLayer

/-- An `$L$-layer $G$-equivariant neural network` `f_NN = f_L ∘ ⋯ ∘ f_1`, storing the sequence
of layer spaces `V 0, …, V L`, their `G`-representations `ρ 0, …, ρ L`, finite basis index types
`ι 0, …, ι (L - 1)`, and `$G$-equivariant` layers `layers r` from `V r` to `V (r + 1)`. -/
structure EquivariantNeuralNetwork (G : Type*) [Monoid G] (L : ℕ) where
  /-- Underlying vector spaces `V_0, …, V_L` of the network. -/
  V : Fin (L + 1) → Type u
  /-- Additive group structure on each layer space `V_r`. -/
  [instAddCommGroup : ∀ r, AddCommGroup (V r)]
  /-- Real vector space structure on each layer space `V_r`. -/
  [instModule : ∀ r, Module ℝ (V r)]
  /-- Group representation `ρ_r` of `G` on `V_r`. -/
  ρ : ∀ r : Fin (L + 1), Representation ℝ G (V r)
  /-- Basis index type for the output space of each layer. -/
  ι : Fin L → Type v
  /-- Finiteness of each layer basis index type. -/
  [instFinite : ∀ r, Finite (ι r)]
  /-- The `$L$` equivariant layers `f_1, …, f_L`. -/
  layers : ∀ r : Fin L, EquivariantLayer (ρ r.castSucc) (ρ r.succ) (ι r)

namespace EquivariantNeuralNetwork

instance instAddCommGroupLayer {G : Type*} [Monoid G] {L : ℕ}
    (net : EquivariantNeuralNetwork.{u, v} G L) (r : Fin (L + 1)) : AddCommGroup (net.V r) :=
  net.instAddCommGroup r

instance instModuleLayer {G : Type*} [Monoid G] {L : ℕ}
    (net : EquivariantNeuralNetwork.{u, v} G L) (r : Fin (L + 1)) : Module ℝ (net.V r) :=
  net.instModule r

instance instFiniteLayer {G : Type*} [Monoid G] {L : ℕ}
    (net : EquivariantNeuralNetwork.{u, v} G L) (r : Fin L) : Finite (net.ι r) :=
  net.instFinite r

/-- The initial `$L$-layer` prefix `f_L ∘ ⋯ ∘ f_1` of an `$(L + 1)$-layer` network. -/
@[expose]
def init {G : Type*} [Monoid G] {L : ℕ}
    (net : EquivariantNeuralNetwork.{u, v} G (L + 1)) : EquivariantNeuralNetwork.{u, v} G L where
  V r := net.V r.castSucc
  instAddCommGroup r := net.instAddCommGroup r.castSucc
  instModule r := net.instModule r.castSucc
  ρ r := net.ρ r.castSucc
  ι r := net.ι r.castSucc
  instFinite r := net.instFinite r.castSucc
  layers r := net.layers r.castSucc

/-- Evaluation `f_NN = f_L ∘ ⋯ ∘ f_1 : V 0 → V (Fin.last L)` of an `$L$-layer` `$G$-equivariant`
neural network. -/
noncomputable def eval {G : Type*} [Monoid G] {L : ℕ}
    (net : EquivariantNeuralNetwork.{u, v} G L) (v₀ : net.V 0) : net.V (Fin.last L) :=
  Fin.dfoldl L net.V (fun r v ↦ (net.layers r).eval v) v₀

theorem eval_def {G : Type*} [Monoid G] {L : ℕ}
    (net : EquivariantNeuralNetwork.{u, v} G L) (v₀ : net.V 0) :
    net.eval v₀ = Fin.dfoldl L net.V (fun r v ↦ (net.layers r).eval v) v₀ := by rfl

@[simp]
theorem eval_zero {G : Type*} [Monoid G]
    (net : EquivariantNeuralNetwork.{u, v} G 0) (v₀ : net.V 0) :
    net.eval v₀ = v₀ := by
  rw [eval_def]; exact Fin.dfoldl_zero (fun r v ↦ (net.layers r).eval v) v₀

@[simp]
theorem eval_succ {G : Type*} [Monoid G] {L : ℕ}
    (net : EquivariantNeuralNetwork.{u, v} G (L + 1)) (v₀ : net.V 0) :
    net.eval v₀ = (net.layers (Fin.last L)).eval (net.init.eval v₀) := by
  change Fin.dfoldl (L + 1) net.V (fun r v ↦ (net.layers r).eval v) v₀ =
    (net.layers (Fin.last L)).eval
      (Fin.dfoldl L net.init.V (fun r v ↦ (net.init.layers r).eval v) v₀)
  exact Fin.dfoldl_succ_last (fun r v ↦ (net.layers r).eval v) v₀

/-- Every `$L$-layer $G$-equivariant neural network` defines a `$G$-equivariant` map from its
input representation `(V 0, ρ 0)` to its final output representation `(V L, ρ L)`. -/
theorem isEquivariantMap_eval {G : Type*} [Monoid G] {L : ℕ}
    (net : EquivariantNeuralNetwork.{u, v} G L) :
    IsEquivariantMap (net.ρ 0) (net.ρ (Fin.last L)) net.eval := by
  induction L with
  | zero =>
    rw [isEquivariantMap_iff]; intro g v; simp only [eval_zero]; rfl
  | succ L ih =>
    have hcomp : net.eval = (net.layers (Fin.last L)).eval ∘ net.init.eval :=
      funext net.eval_succ
    rw [hcomp]
    exact (net.layers (Fin.last L)).isEquivariantMap_eval.comp (ih net.init)

/-- Choosing the final-layer representation to be isomorphic to the one-dimensional trivial
representation `(ℝ, Representation.trivial ℝ G ℝ)` makes the network `$G$-invariant`. -/
theorem isInvariantMap_of_equiv_trivial {G : Type*} [Monoid G] {L : ℕ}
    (net : EquivariantNeuralNetwork.{u, v} G L)
    (e : (net.ρ (Fin.last L)).Equiv (Representation.trivial ℝ G ℝ)) :
    IsInvariantMap (net.ρ 0) (fun v₀ ↦ e (net.eval v₀)) := by
  rw [isInvariantMap_def]
  exact (isEquivariantMap_coe_intertwiningMap e.toIntertwiningMap).comp net.isEquivariantMap_eval

/-- When the final layer space `net.V (Fin.last L)` is `ℝ` carrying
`Representation.trivial ℝ G ℝ`, the network evaluation is `$G$-invariant`. -/
theorem isInvariantMap_of_last_eq_trivial {G : Type*} [Monoid G] {L : ℕ}
    (net : EquivariantNeuralNetwork.{0, v} G L) (hV : net.V (Fin.last L) = ℝ)
    (hρ : HEq (net.ρ (Fin.last L)) (Representation.trivial ℝ G ℝ))
    (hA : HEq (net.instAddCommGroup (Fin.last L)) (inferInstance : AddCommGroup ℝ) := by rfl)
    (hM : HEq (net.instModule (Fin.last L)) (inferInstance : Module ℝ ℝ) := by rfl) :
    IsInvariantMap (net.ρ 0) (fun v₀ ↦ cast hV (net.eval v₀)) := by
  have key : ∀ (W : Type) (instA : AddCommGroup W) (instM : Module ℝ W)
      (σ : @Representation ℝ G W _ _ instA.toAddCommMonoid instM) (w : W) (hW : W = ℝ)
      (_ : HEq instA (inferInstance : AddCommGroup ℝ))
      (_ : HEq instM (inferInstance : Module ℝ ℝ))
      (_ : HEq σ (Representation.trivial ℝ G ℝ)) (g : G),
      cast hW (σ g w) = cast hW w := by
    intro W instA instM σ w hW hA' hM' hσ g
    subst hW; cases eq_of_heq hA'; cases eq_of_heq hM'; cases eq_of_heq hσ; rfl
  rw [isInvariantMap_iff]; intro g v₀; rw [net.isEquivariantMap_eval g v₀]
  exact key _ _ _ _ _ hV hA hM hρ g

end EquivariantNeuralNetwork

end NeuralNetworks

/-! ### Section 4: The Classical Groups $O(n)$, $SO(n)$, and $Sp(2m)$ and Their Forms -/

/-- A matrix `A : Matrix (Fin n) (Fin n) ℝ` belongs to `Matrix.orthogonalGroup (Fin n) ℝ` if and
only if multiplication by `A` preserves the Euclidean inner product `x ⬝ᵥ y` on `Fin n → ℝ`. -/
theorem mem_orthogonalGroup_iff_dotProduct {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔
      ∀ x y : Fin n → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.mem_orthogonalGroup_iff']
  refine ⟨fun hA x y ↦ ?_, fun h ↦ ?_⟩
  · rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec]; simp [hA]
  · ext i j
    have hij := h (Pi.single i 1) (Pi.single j 1)
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec] at hij
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hij

/-- `SO(n) = O(n) ∩ SL(n)` at the matrix level: a real `n × n` matrix belongs to
`Matrix.specialOrthogonalGroup (Fin n) ℝ` if and only if it belongs to
`Matrix.orthogonalGroup (Fin n) ℝ` and arises from `Matrix.SpecialLinearGroup (Fin n) ℝ`. -/
theorem mem_specialOrthogonalGroup_iff_orthogonal_and_specialLinear {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ↔
      A ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        ∃ g : Matrix.SpecialLinearGroup (Fin n) ℝ, (g : Matrix (Fin n) (Fin n) ℝ) = A := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine and_congr_right fun _ ↦ ⟨fun hdet ↦ ⟨⟨A, hdet⟩, rfl⟩, fun ⟨g, hg⟩ ↦ hg ▸ g.2⟩

/-- Inclusion homomorphism `SO(n) →* O(n)` as matrix groups over `ℝ`. -/
def specialOrthogonalToOrthogonal (n : ℕ) :
    Matrix.specialOrthogonalGroup (Fin n) ℝ →* Matrix.orthogonalGroup (Fin n) ℝ where
  toFun g := ⟨g.1, g.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coe_specialOrthogonalToOrthogonal {n : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ((specialOrthogonalToOrthogonal n g : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = g := by rfl

/-- Canonical embedding `SO(n) →* GL(n, ℝ)`. -/
def specialOrthogonalGroupToGL (n : ℕ) :
    Matrix.specialOrthogonalGroup (Fin n) ℝ →* GL (Fin n) ℝ :=
  (TauCeti.orthogonalGroupToGL ℝ n).comp (specialOrthogonalToOrthogonal n)

theorem specialOrthogonalGroupToGL_def (n : ℕ) :
    specialOrthogonalGroupToGL n =
      (TauCeti.orthogonalGroupToGL ℝ n).comp (specialOrthogonalToOrthogonal n) := by rfl

@[simp]
theorem coe_specialOrthogonalGroupToGL {n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ((specialOrthogonalGroupToGL n g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = g := by
  rw [specialOrthogonalGroupToGL_def, MonoidHom.comp_apply, TauCeti.orthogonalGroupToGL_coe,
    coe_specialOrthogonalToOrthogonal]

/-- Subgroup identity `SO(n) = O(n) ∩ SL(n)` inside `GL (Fin n) ℝ`. -/
theorem range_specialOrthogonalGroupToGL_eq_inf (n : ℕ) :
    (specialOrthogonalGroupToGL n).range =
      (TauCeti.orthogonalGroupToGL ℝ n).range ⊓
        (Matrix.SpecialLinearGroup.toGL (n := Fin n) (R := ℝ)).range := by
  ext g
  simp only [MonoidHom.mem_range, Subgroup.mem_inf]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨⟨specialOrthogonalToOrthogonal n s, by rfl⟩, ⟨⟨s.1, s.2.2⟩, ?_⟩⟩
    ext i j; rw [coe_specialOrthogonalGroupToGL]; rfl
  · rintro ⟨⟨o, ho⟩, ⟨l, hl⟩⟩
    have hmat : (o : Matrix (Fin n) (Fin n) ℝ) = (l : Matrix (Fin n) (Fin n) ℝ) := by
      calc (o : Matrix (Fin n) (Fin n) ℝ)
        _ = (TauCeti.orthogonalGroupToGL ℝ n o : Matrix (Fin n) (Fin n) ℝ) :=
          (TauCeti.orthogonalGroupToGL_coe ℝ n o).symm
        _ = (g : Matrix (Fin n) (Fin n) ℝ) := by rw [ho]
        _ = (Matrix.SpecialLinearGroup.toGL l : Matrix (Fin n) (Fin n) ℝ) := by rw [← hl]
        _ = (l : Matrix (Fin n) (Fin n) ℝ) := rfl
    exact ⟨⟨o.1, o.2, hmat.symm ▸ l.2⟩, ho⟩

/-- Symplectic sign coefficients `ε_{i,j}` on `Fin m ⊕ Fin m`, where `Sum.inl α` indexes `e_α` and
`Sum.inr α` indexes `e_{α'}`: `ε_{α, β'} = δ_{α,β}`, `ε_{α', β} = -δ_{α,β}`, and `0` otherwise. -/
def symplecticEpsilon (m : ℕ) : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → ℝ
  | Sum.inl α, Sum.inr β => if α = β then 1 else 0
  | Sum.inr α, Sum.inl β => -(if α = β then 1 else 0)
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inr _, Sum.inr _ => 0

@[simp]
theorem symplecticEpsilon_inl_inl (m : ℕ) (α β : Fin m) :
    symplecticEpsilon m (Sum.inl α) (Sum.inl β) = 0 := by rfl

@[simp]
theorem symplecticEpsilon_inr_inr (m : ℕ) (α β : Fin m) :
    symplecticEpsilon m (Sum.inr α) (Sum.inr β) = 0 := by rfl

@[simp]
theorem symplecticEpsilon_inl_inr (m : ℕ) (α β : Fin m) :
    symplecticEpsilon m (Sum.inl α) (Sum.inr β) = if α = β then 1 else 0 := by rfl

@[simp]
theorem symplecticEpsilon_inr_inl (m : ℕ) (α β : Fin m) :
    symplecticEpsilon m (Sum.inr α) (Sum.inl β) = -(if α = β then 1 else 0) := by rfl

theorem symplecticEpsilon_swap (m : ℕ) (i j : Fin m ⊕ Fin m) :
    symplecticEpsilon m i j = -symplecticEpsilon m j i := by
  cases i <;> cases j <;> simp [eq_comm]

@[simp]
theorem symplecticEpsilon_self (m : ℕ) (i : Fin m ⊕ Fin m) :
    symplecticEpsilon m i i = 0 := by cases i <;> simp

/-- The matrix `(ε_{i,j})` equals `-Matrix.J (Fin m) ℝ`. -/
theorem of_symplecticEpsilon_eq_neg_J (m : ℕ) :
    Matrix.of (symplecticEpsilon m) = -Matrix.J (Fin m) ℝ := by
  ext (α | α) (β | β) <;> simp [Matrix.J, Matrix.one_apply]

/-- Skew-symmetric bilinear pairing `⟨x, y⟩ = ∑ r, (x_r y_{r'} - x_{r'} y_r)` on
`(Fin m ⊕ Fin m) → ℝ`. -/
def skewProduct (m : ℕ) (x y : (Fin m ⊕ Fin m) → ℝ) : ℝ :=
  ∑ r : Fin m, (x (Sum.inl r) * y (Sum.inr r) - x (Sum.inr r) * y (Sum.inl r))

theorem skewProduct_def (m : ℕ) (x y : (Fin m ⊕ Fin m) → ℝ) :
    skewProduct m x y =
      ∑ r : Fin m, (x (Sum.inl r) * y (Sum.inr r) - x (Sum.inr r) * y (Sum.inl r)) := by rfl

/-- Expansion `⟨x, y⟩ = ∑_{i,j} ε_{i,j} x_i y_j` in terms of `symplecticEpsilon`. -/
theorem skewProduct_eq_sum_symplecticEpsilon (m : ℕ) (x y : (Fin m ⊕ Fin m) → ℝ) :
    skewProduct m x y =
      ∑ i : Fin m ⊕ Fin m, ∑ j : Fin m ⊕ Fin m, symplecticEpsilon m i j * x i * y j := by
  rw [skewProduct_def]
  simp only [Fintype.sum_sum_type, symplecticEpsilon_inl_inl, symplecticEpsilon_inr_inr,
    symplecticEpsilon_inl_inr, symplecticEpsilon_inr_inl, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero, ite_mul, one_mul, neg_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [sub_eq_add_neg]

/-- Comparison with `TauCeti.stdSymplecticBilinForm`: `skewProduct m x y` differs from
`TauCeti.stdSymplecticBilinForm ℝ m x y` by a global minus sign. -/
theorem skewProduct_eq_neg_stdSymplecticBilinForm (m : ℕ) (x y : (Fin m ⊕ Fin m) → ℝ) :
    skewProduct m x y = -TauCeti.stdSymplecticBilinForm ℝ m x y := by
  rw [TauCeti.stdSymplecticBilinForm_apply, skewProduct_eq_sum_symplecticEpsilon]
  have hJ : ∀ i j, symplecticEpsilon m i j = -Matrix.J (Fin m) ℝ i j := fun i j ↦ by
    simpa using congr_fun₂ (of_symplecticEpsilon_eq_neg_J m) i j
  simp only [hJ, dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `skewProduct m` bundled as a `LinearMap.BilinForm ℝ ((Fin m ⊕ Fin m) → ℝ)`. -/
noncomputable def skewProductBilinForm (m : ℕ) : LinearMap.BilinForm ℝ ((Fin m ⊕ Fin m) → ℝ) :=
  -TauCeti.stdSymplecticBilinForm ℝ m

theorem skewProductBilinForm_def (m : ℕ) :
    skewProductBilinForm m = -TauCeti.stdSymplecticBilinForm ℝ m := by rfl

@[simp]
theorem skewProductBilinForm_apply (m : ℕ) (x y : (Fin m ⊕ Fin m) → ℝ) :
    skewProductBilinForm m x y = skewProduct m x y := by
  rw [skewProductBilinForm_def, LinearMap.neg_apply, LinearMap.neg_apply,
    skewProduct_eq_neg_stdSymplecticBilinForm]

theorem skewProduct_swap (m : ℕ) (x y : (Fin m ⊕ Fin m) → ℝ) :
    skewProduct m x y = -skewProduct m y x := by
  rw [skewProduct_def, skewProduct_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem isAlt_skewProductBilinForm (m : ℕ) : (skewProductBilinForm m).IsAlt := by
  rw [skewProductBilinForm_def]
  exact (TauCeti.isAlt_stdSymplecticBilinForm ℝ m).neg

theorem nondegenerate_skewProductBilinForm (m : ℕ) : (skewProductBilinForm m).Nondegenerate := by
  have h := TauCeti.stdSymplecticBilinForm_nondegenerate ℝ m
  refine ⟨fun x hx ↦ h.1 x fun y ↦ ?_, fun y hy ↦ h.2 y fun x ↦ ?_⟩
  · simpa [skewProductBilinForm_def] using hx y
  · simpa [skewProductBilinForm_def] using hy x

/-- Symplectic basis pairing relations `⟨e_i, e_j⟩ = ε_{i,j}` on `Pi.single`. -/
@[simp]
theorem skewProduct_single_single (m : ℕ) (i j : Fin m ⊕ Fin m) :
    skewProduct m (Pi.single i 1) (Pi.single j 1) = symplecticEpsilon m i j := by
  rw [skewProduct_eq_neg_stdSymplecticBilinForm, TauCeti.stdSymplecticBilinForm_single_single,
    ← Matrix.neg_apply, ← of_symplecticEpsilon_eq_neg_J, Matrix.of_apply]

/-- A matrix `A` belongs to `Matrix.symplecticGroup (Fin m) ℝ` if and only if multiplication by `A`
preserves `skewProduct m` on `(Fin m ⊕ Fin m) → ℝ`. -/
theorem mem_symplecticGroup_iff_skewProduct {m : ℕ}
    {A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ} :
    A ∈ Matrix.symplecticGroup (Fin m) ℝ ↔
      ∀ x y : (Fin m ⊕ Fin m) → ℝ, skewProduct m (A *ᵥ x) (A *ᵥ y) = skewProduct m x y := by
  rw [SymplecticGroup.mem_iff']
  constructor
  · intro hA x y
    simp only [skewProduct_eq_neg_stdSymplecticBilinForm, neg_inj,
      TauCeti.stdSymplecticBilinForm_apply]
    rw [← Matrix.vecMul_transpose A x, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hA, Matrix.dotProduct_mulVec]
  · intro h
    ext i j
    have hij := h (Pi.single i 1) (Pi.single j 1)
    simp only [skewProduct_eq_neg_stdSymplecticBilinForm, neg_inj,
      TauCeti.stdSymplecticBilinForm_apply] at hij
    rw [← Matrix.vecMul_transpose A (Pi.single i 1), Matrix.dotProduct_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
      ← Matrix.mul_assoc, Matrix.dotProduct_mulVec] at hij
    simpa [Matrix.single_vecMul, dotProduct_single] using hij

/-! ### Section 5 (Part 1): Tensor-Power Representations and Invariant Bilinear Forms -/

/-- Tensor-power representation `(ℝ^n)^{⊗ k}` of the orthogonal group `O(n)`. -/
noncomputable def orthogonalTensorRep (n k : ℕ) :
    Representation ℝ (Matrix.orthogonalGroup (Fin n) ℝ) (⨂[ℝ]^k (Fin n → ℝ)) :=
  (TauCeti.stdOrthogonalRep ℝ n).tensorPower k

theorem orthogonalTensorRep_def (n k : ℕ) :
    orthogonalTensorRep n k = (TauCeti.stdOrthogonalRep ℝ n).tensorPower k := by rfl

theorem orthogonalTensorRep_apply (n k : ℕ) (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalTensorRep n k g =
      PiTensorProduct.map (fun _ : Fin k ↦ (g : Matrix (Fin n) (Fin n) ℝ).mulVecLin) := by
  rw [orthogonalTensorRep_def, Representation.tensorPower_apply]
  congr 1; ext r : 1
  exact TauCeti.stdOrthogonalRep_apply ℝ n g

@[simp]
theorem orthogonalTensorRep_tprod (n k : ℕ) (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (v : Fin k → Fin n → ℝ) :
    orthogonalTensorRep n k g (PiTensorProduct.tprod ℝ v) =
      PiTensorProduct.tprod ℝ (fun r ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v r) := by
  simp [orthogonalTensorRep_apply, PiTensorProduct.map_tprod]

/-- Standard representation of `SO(n)` on `Fin n → ℝ`, obtained by restricting
`TauCeti.stdOrthogonalRep ℝ n` along `SO(n) →* O(n)`. -/
def stdSpecialOrthogonalRep (n : ℕ) :
    Representation ℝ (Matrix.specialOrthogonalGroup (Fin n) ℝ) (Fin n → ℝ) :=
  (TauCeti.stdOrthogonalRep ℝ n).comp (specialOrthogonalToOrthogonal n)

theorem stdSpecialOrthogonalRep_def (n : ℕ) :
    stdSpecialOrthogonalRep n =
      (TauCeti.stdOrthogonalRep ℝ n).comp (specialOrthogonalToOrthogonal n) := by rfl

theorem stdSpecialOrthogonalRep_apply (n : ℕ) (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    stdSpecialOrthogonalRep n g = (g : Matrix (Fin n) (Fin n) ℝ).mulVecLin := by
  rw [stdSpecialOrthogonalRep_def, MonoidHom.comp_apply, TauCeti.stdOrthogonalRep_apply,
    coe_specialOrthogonalToOrthogonal]

@[simp]
theorem stdSpecialOrthogonalRep_apply_apply (n : ℕ)
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    stdSpecialOrthogonalRep n g v = (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := by
  rw [stdSpecialOrthogonalRep_apply, Matrix.mulVecLin_apply]

/-- Tensor-power representation `(ℝ^n)^{⊗ k}` of the special orthogonal group `SO(n)`. -/
noncomputable def specialOrthogonalTensorRep (n k : ℕ) :
    Representation ℝ (Matrix.specialOrthogonalGroup (Fin n) ℝ) (⨂[ℝ]^k (Fin n → ℝ)) :=
  (stdSpecialOrthogonalRep n).tensorPower k

theorem specialOrthogonalTensorRep_def (n k : ℕ) :
    specialOrthogonalTensorRep n k = (stdSpecialOrthogonalRep n).tensorPower k := by rfl

theorem specialOrthogonalTensorRep_eq_comp (n k : ℕ) :
    specialOrthogonalTensorRep n k =
      (orthogonalTensorRep n k).comp (specialOrthogonalToOrthogonal n) := by
  ext g : 1
  simp [specialOrthogonalTensorRep_def, orthogonalTensorRep_def, Representation.tensorPower_apply,
    stdSpecialOrthogonalRep_def]

theorem specialOrthogonalTensorRep_apply (n k : ℕ)
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    specialOrthogonalTensorRep n k g =
      PiTensorProduct.map (fun _ : Fin k ↦ (g : Matrix (Fin n) (Fin n) ℝ).mulVecLin) := by
  rw [specialOrthogonalTensorRep_eq_comp, MonoidHom.comp_apply, orthogonalTensorRep_apply,
    coe_specialOrthogonalToOrthogonal]

@[simp]
theorem specialOrthogonalTensorRep_tprod (n k : ℕ)
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (v : Fin k → Fin n → ℝ) :
    specialOrthogonalTensorRep n k g (PiTensorProduct.tprod ℝ v) =
      PiTensorProduct.tprod ℝ (fun r ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v r) := by
  simp [specialOrthogonalTensorRep_apply, PiTensorProduct.map_tprod]

/-- Tensor-power representation `(ℝ^{2m})^{⊗ k}` of the symplectic group `Sp(2m)`. -/
noncomputable def symplecticTensorRep (m k : ℕ) :
    Representation ℝ (Matrix.symplecticGroup (Fin m) ℝ) (⨂[ℝ]^k ((Fin m ⊕ Fin m) → ℝ)) :=
  (TauCeti.stdSymplecticRep ℝ m).tensorPower k

theorem symplecticTensorRep_def (m k : ℕ) :
    symplecticTensorRep m k = (TauCeti.stdSymplecticRep ℝ m).tensorPower k := by rfl

theorem symplecticTensorRep_apply (m k : ℕ) (g : Matrix.symplecticGroup (Fin m) ℝ) :
    symplecticTensorRep m k g =
      PiTensorProduct.map
        (fun _ : Fin k ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ).mulVecLin) := by
  rw [symplecticTensorRep_def, Representation.tensorPower_apply]
  congr 1; ext r : 1
  exact TauCeti.stdSymplecticRep_apply ℝ m g

@[simp]
theorem symplecticTensorRep_tprod (m k : ℕ) (g : Matrix.symplecticGroup (Fin m) ℝ)
    (v : Fin k → (Fin m ⊕ Fin m) → ℝ) :
    symplecticTensorRep m k g (PiTensorProduct.tprod ℝ v) =
      PiTensorProduct.tprod ℝ
        (fun r ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ v r) := by
  simp [symplecticTensorRep_apply, PiTensorProduct.map_tprod]

/-- Induced symplectic product basis of `(ℝ^{2m})^{⊗ k}`. -/
noncomputable def symplecticTensorBasis (m k : ℕ) :
    Module.Basis (Fin k → (Fin m ⊕ Fin m)) ℝ (⨂[ℝ]^k ((Fin m ⊕ Fin m) → ℝ)) :=
  Basis.piTensorProduct (fun _ : Fin k ↦ Pi.basisFun ℝ (Fin m ⊕ Fin m))

theorem symplecticTensorBasis_def (m k : ℕ) :
    symplecticTensorBasis m k =
      Basis.piTensorProduct (fun _ : Fin k ↦ Pi.basisFun ℝ (Fin m ⊕ Fin m)) := by rfl

@[simp]
theorem symplecticTensorBasis_apply (m k : ℕ) (f : Fin k → (Fin m ⊕ Fin m)) :
    symplecticTensorBasis m k f =
      PiTensorProduct.tprod ℝ (fun r ↦ Pi.single (f r) (1 : ℝ)) := by
  simp [symplecticTensorBasis_def]

/-- Symmetric bilinear form on `(ℝ^n)^{⊗ k}` induced by the Euclidean inner product on `ℝ^n`,
realizing `(v_1 ⊗ ⋯ ⊗ v_k, w_1 ⊗ ⋯ ⊗ w_k) ↦ ∏ r, (v_r ⬝ᵥ w_r)`. -/
noncomputable def orthogonalTensorBilinForm (n k : ℕ) :
    LinearMap.BilinForm ℝ (⨂[ℝ]^k (Fin n → ℝ)) :=
  TauCeti.tensorPowerForm (𝕜 := ℝ) n k

theorem orthogonalTensorBilinForm_def (n k : ℕ) :
    orthogonalTensorBilinForm n k = TauCeti.tensorPowerForm (𝕜 := ℝ) n k := by rfl

@[simp]
theorem orthogonalTensorBilinForm_tprod (n k : ℕ) (v w : Fin k → Fin n → ℝ) :
    orthogonalTensorBilinForm n k (PiTensorProduct.tprod ℝ v) (PiTensorProduct.tprod ℝ w) =
      ∏ r : Fin k, v r ⬝ᵥ w r := by
  rw [orthogonalTensorBilinForm_def, TauCeti.tensorPowerForm_tprod_tprod]
  simp

theorem isSymm_orthogonalTensorBilinForm (n k : ℕ) :
    (orthogonalTensorBilinForm n k).IsSymm := by
  rw [orthogonalTensorBilinForm_def, LinearMap.BilinForm.isSymm_iff]
  exact TauCeti.isSymm_tensorPowerForm (𝕜 := ℝ) (n := n) (d := k)

theorem nondegenerate_orthogonalTensorBilinForm (n k : ℕ) :
    (orthogonalTensorBilinForm n k).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · by_contra hne
    have hpos := TauCeti.tensorPowerForm_apply_self_pos (𝕜 := ℝ) (n := n) (d := k) hne
    rw [← orthogonalTensorBilinForm_def] at hpos
    exact hpos.ne' (hx x)
  · by_contra hne
    have hpos := TauCeti.tensorPowerForm_apply_self_pos (𝕜 := ℝ) (n := n) (d := k) hne
    rw [← orthogonalTensorBilinForm_def] at hpos
    exact hpos.ne' (hy y)

theorem orthogonalTensorBilinForm_orthogonalTensorRep (n k : ℕ)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (x y : ⨂[ℝ]^k (Fin n → ℝ)) :
    orthogonalTensorBilinForm n k (orthogonalTensorRep n k g x) (orthogonalTensorRep n k g y) =
      orthogonalTensorBilinForm n k x y := by
  have hcomp : (orthogonalTensorBilinForm n k).comp
      (orthogonalTensorRep n k g) (orthogonalTensorRep n k g) = orthogonalTensorBilinForm n k := by
    refine (TauCeti.tensorPowerBasis ℝ n k).ext fun f ↦
      (TauCeti.tensorPowerBasis ℝ n k).ext fun h ↦ ?_
    simp only [LinearMap.BilinForm.comp_apply, TauCeti.tensorPowerBasis_apply,
      orthogonalTensorRep_tprod, orthogonalTensorBilinForm_tprod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simpa [TauCeti.stdOrthogonalRep_apply_apply] using
      TauCeti.stdOrthogonalRep_dotProduct_stdOrthogonalRep ℝ n g
        (Pi.single (f r) 1) (Pi.single (h r) 1)
  exact LinearMap.congr_fun₂ hcomp x y

theorem orthogonalTensorBilinForm_specialOrthogonalTensorRep (n k : ℕ)
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (x y : ⨂[ℝ]^k (Fin n → ℝ)) :
    orthogonalTensorBilinForm n k
        (specialOrthogonalTensorRep n k g x) (specialOrthogonalTensorRep n k g y) =
      orthogonalTensorBilinForm n k x y := by
  rw [specialOrthogonalTensorRep_eq_comp]
  exact orthogonalTensorBilinForm_orthogonalTensorRep n k (specialOrthogonalToOrthogonal n g) x y

/-- Induced tensor-power bilinear form `∏ r, B (v r) (w r)` on `⨂[ℝ]^k V` for a bilinear form
`B : LinearMap.BilinForm ℝ V`. -/
private noncomputable def tensorPowerBilinLift {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k : ℕ) (B : LinearMap.BilinForm ℝ V) : LinearMap.BilinForm ℝ (⨂[ℝ]^k V) :=
  PiTensorProduct.lift
    { toFun := fun v ↦
        PiTensorProduct.lift
          ((MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap (fun r ↦ B (v r)))
      map_update_add' := fun {dec} v i x y ↦ by
        ext w
        simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.lift.tprod,
          LinearMap.add_apply, MultilinearMap.compLinearMap_apply,
          MultilinearMap.mkPiAlgebra_apply]
        have hupd : ∀ z, (fun r ↦ B (Function.update v i z r) (w r)) =
            Function.update (fun r ↦ B (v r) (w r)) i (B z (w i)) := fun z ↦ by
          ext r; by_cases hr : r = i <;> simp [hr]
        rw [hupd (x + y), hupd x, hupd y,
          Finset.prod_update_of_mem (Finset.mem_univ i),
          Finset.prod_update_of_mem (Finset.mem_univ i),
          Finset.prod_update_of_mem (Finset.mem_univ i)]
        simp [add_mul]
      map_update_smul' := fun {dec} v i c x ↦ by
        ext w
        simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.lift.tprod,
          LinearMap.smul_apply, MultilinearMap.compLinearMap_apply,
          MultilinearMap.mkPiAlgebra_apply]
        have hupd : ∀ z, (fun r ↦ B (Function.update v i z r) (w r)) =
            Function.update (fun r ↦ B (v r) (w r)) i (B z (w i)) := fun z ↦ by
          ext r; by_cases hr : r = i <;> simp [hr]
        rw [hupd (c • x), hupd x,
          Finset.prod_update_of_mem (Finset.mem_univ i),
          Finset.prod_update_of_mem (Finset.mem_univ i)]
        simp [mul_assoc] }

/-- Bilinear form on `(ℝ^{2m})^{⊗ k}` induced by `skewProduct m`, mapping pure tensors to
`∏ r : Fin k, skewProduct m (v r) (w r)`. -/
noncomputable def symplecticTensorBilinForm (m k : ℕ) :
    LinearMap.BilinForm ℝ (⨂[ℝ]^k ((Fin m ⊕ Fin m) → ℝ)) :=
  tensorPowerBilinLift k (skewProductBilinForm m)

theorem symplecticTensorBilinForm_def (m k : ℕ) :
    symplecticTensorBilinForm m k =
      (symplecticTensorBasis m k).constr ℝ (fun f ↦
        (symplecticTensorBasis m k).constr ℝ (fun g ↦
          ∏ r : Fin k, symplecticEpsilon m (f r) (g r))) := by
  refine (symplecticTensorBasis m k).ext fun f ↦ (symplecticTensorBasis m k).ext fun g ↦ ?_
  rw [Module.Basis.constr_basis, Module.Basis.constr_basis]
  simp [symplecticTensorBilinForm, tensorPowerBilinLift]

@[simp]
theorem symplecticTensorBilinForm_tprod (m k : ℕ) (v w : Fin k → (Fin m ⊕ Fin m) → ℝ) :
    symplecticTensorBilinForm m k (PiTensorProduct.tprod ℝ v) (PiTensorProduct.tprod ℝ w) =
      ∏ r : Fin k, skewProduct m (v r) (w r) := by
  simp [symplecticTensorBilinForm, tensorPowerBilinLift]

theorem symplecticTensorBilinForm_symplecticTensorRep (m k : ℕ)
    (g : Matrix.symplecticGroup (Fin m) ℝ) (x y : ⨂[ℝ]^k ((Fin m ⊕ Fin m) → ℝ)) :
    symplecticTensorBilinForm m k (symplecticTensorRep m k g x) (symplecticTensorRep m k g y) =
      symplecticTensorBilinForm m k x y := by
  have hcomp : (symplecticTensorBilinForm m k).comp
      (symplecticTensorRep m k g) (symplecticTensorRep m k g) = symplecticTensorBilinForm m k := by
    refine (symplecticTensorBasis m k).ext fun f ↦ (symplecticTensorBasis m k).ext fun h ↦ ?_
    simp only [LinearMap.BilinForm.comp_apply, symplecticTensorBasis_apply,
      symplecticTensorRep_tprod, symplecticTensorBilinForm_tprod]
    exact Finset.prod_congr rfl fun r _ ↦
      (mem_symplecticGroup_iff_skewProduct.mp g.2) _ _
  exact LinearMap.congr_fun₂ hcomp x y

private def symplecticDualIdx {m : ℕ} : Fin m ⊕ Fin m → Fin m ⊕ Fin m
  | Sum.inl α => Sum.inr α
  | Sum.inr α => Sum.inl α

private theorem symplecticEpsilon_symplecticDualIdx_eq_zero {m : ℕ} {i j : Fin m ⊕ Fin m}
    (h : i ≠ j) : symplecticEpsilon m i (symplecticDualIdx j) = 0 := by
  cases i with
  | inl α =>
    cases j with
    | inl β => simp [symplecticDualIdx, show α ≠ β from fun hab ↦ h (hab ▸ rfl)]
    | inr β => simp [symplecticDualIdx]
  | inr α =>
    cases j with
    | inl β => simp [symplecticDualIdx]
    | inr β => simp [symplecticDualIdx, show α ≠ β from fun hab ↦ h (hab ▸ rfl)]

private theorem symplecticEpsilon_symplecticDualIdx_ne_zero {m : ℕ} (i : Fin m ⊕ Fin m) :
    symplecticEpsilon m i (symplecticDualIdx i) ≠ 0 := by cases i <;> simp [symplecticDualIdx]

theorem nondegenerate_symplecticTensorBilinForm (m k : ℕ) :
    (symplecticTensorBilinForm m k).Nondegenerate := by
  have : Module.Finite ℝ (⨂[ℝ]^k ((Fin m ⊕ Fin m) → ℝ)) :=
    Module.Finite.of_basis (symplecticTensorBasis m k)
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  apply (symplecticTensorBasis m k).repr.injective
  ext f; simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hval := hx (symplecticTensorBasis m k (fun r ↦ symplecticDualIdx (f r)))
  rw [← (symplecticTensorBasis m k).sum_repr x, map_sum, LinearMap.sum_apply] at hval
  have hsingle :
      ∑ g : Fin k → Fin m ⊕ Fin m,
        symplecticTensorBilinForm m k
          ((symplecticTensorBasis m k).repr x g • symplecticTensorBasis m k g)
            (symplecticTensorBasis m k (fun r ↦ symplecticDualIdx (f r))) =
        (symplecticTensorBasis m k).repr x f *
          ∏ r : Fin k, symplecticEpsilon m (f r) (symplecticDualIdx (f r)) := by
    rw [Finset.sum_eq_single f]
    · simp [map_smul, LinearMap.smul_apply]
    · intro g _ hgf
      obtain ⟨r, hgr⟩ : ∃ r, g r ≠ f r := Function.ne_iff.mp hgf
      simp only [map_smul, LinearMap.smul_apply, symplecticTensorBasis_apply,
        symplecticTensorBilinForm_tprod, skewProduct_single_single, smul_eq_mul, mul_eq_zero]
      exact Or.inr (Finset.prod_eq_zero (Finset.mem_univ r)
        (symplecticEpsilon_symplecticDualIdx_eq_zero hgr))
    · intro hf; exact absurd (Finset.mem_univ f) hf
  rw [hsingle, mul_eq_zero] at hval
  exact hval.resolve_right
    (Finset.prod_ne_zero_iff.mpr fun r _ ↦ symplecticEpsilon_symplecticDualIdx_ne_zero (f r))

/-- Canonical isomorphism of representations `(ρ.tensorPower 0) ≃ (Representation.trivial ℝ G ℝ)`
induced by `PiTensorProduct.isEmptyEquiv (Fin 0)`. -/
noncomputable def tensorPowerZeroEquiv {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ G V) :
    (ρ.tensorPower 0).Equiv (Representation.trivial ℝ G ℝ) :=
  Representation.Equiv.mk (PiTensorProduct.isEmptyEquiv (Fin 0)) fun g ↦ by ext x; simp

@[simp]
theorem tensorPowerZeroEquiv_apply {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ G V) (x : ⨂[ℝ]^0 V) :
    tensorPowerZeroEquiv ρ x = PiTensorProduct.isEmptyEquiv (Fin 0) x := by rfl

/-- `l = 0` invariance identification: linear `$G$-equivariant` maps `V^{⊗ k} → V^{⊗ 0}` are
canonically `ℝ`-linearly isomorphic to the submodule `homLinearSubmodule` of `$G$-invariant` linear
functionals `V^{⊗ k} →ₗ[ℝ] ℝ`. -/
noncomputable def intertwiningMapTensorPowerZeroEquiv {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ G V) (k : ℕ) :
    Representation.IntertwiningMap (ρ.tensorPower k) (ρ.tensorPower 0) ≃ₗ[ℝ]
      homLinearSubmodule (ρ.tensorPower k) (Representation.trivial ℝ G ℝ) where
  toFun f :=
    ⟨(PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap ∘ₗ f.toLinearMap, fun g x ↦ by
      have hf := Representation.IntertwiningMap.isIntertwining
        (ρ.tensorPower k) (ρ.tensorPower 0) f g x
      rw [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply, hf]; simp⟩
  invFun φ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap
      (ρ.tensorPower k) (ρ.tensorPower 0)
      ((PiTensorProduct.isEmptyEquiv (Fin 0)).symm.toLinearMap ∘ₗ φ.1) fun g x ↦ by
        have hφ : φ.1 ((ρ.tensorPower k) g x) = φ.1 x := by
          simpa using mem_homLinearSubmodule_iff.mp φ.2 g x
        rw [LinearMap.comp_apply, hφ]; simp
  left_inv f := by ext x; simp
  right_inv φ := by ext x; simp
  map_add' f₁ f₂ := by ext x; simp
  map_smul' c f := by ext x; simp

@[simp]
theorem coe_intertwiningMapTensorPowerZeroEquiv_apply {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ G V) (k : ℕ)
    (f : Representation.IntertwiningMap (ρ.tensorPower k) (ρ.tensorPower 0)) (x : ⨂[ℝ]^k V) :
    (intertwiningMapTensorPowerZeroEquiv ρ k f : (⨂[ℝ]^k V) →ₗ[ℝ] ℝ) x =
      PiTensorProduct.isEmptyEquiv (Fin 0) (f x) := by rfl

private abbrev exampleOrthogonalNetSpace (n : ℕ) : Fin 3 → Type
  | ⟨0, _⟩ => ⨂[ℝ]^2 (Fin n → ℝ)
  | ⟨1, _⟩ => ℝ
  | ⟨2, _⟩ => ℝ

private noncomputable def exampleOrthogonalLayer0 (n : ℕ) :
    EquivariantLayer (orthogonalTensorRep n 2)
      (Representation.trivial ℝ (Matrix.orthogonalGroup (Fin n) ℝ) ℝ) Unit where
  linearMap :=
    LinearMap.intertwiningMap_of_isIntertwiningMap
      (orthogonalTensorRep n 2)
      (Representation.trivial ℝ (Matrix.orthogonalGroup (Fin n) ℝ) ℝ)
      (PiTensorProduct.lift
        { toFun := fun v : Fin 2 → Fin n → ℝ ↦ (v 0) ⬝ᵥ (v 1)
          map_update_add' := fun {dec} v i x y ↦ by
            fin_cases i <;> simp [Function.update, add_dotProduct, dotProduct_add]
          map_update_smul' := fun {dec} v i c x ↦ by
            fin_cases i <;> simp [Function.update, smul_dotProduct, dotProduct_smul] })
      fun g z ↦ by
        induction z using PiTensorProduct.induction_on with
        | smul_tprod c v =>
          simp only [map_smul, PiTensorProduct.lift.tprod, orthogonalTensorRep_tprod,
            Representation.trivial_apply]
          congr 1
          simpa [TauCeti.stdOrthogonalRep_apply_apply] using
            TauCeti.stdOrthogonalRep_dotProduct_stdOrthogonalRep ℝ n g (v 0) (v 1)
        | add x y hx hy =>
          simp only [map_add, Representation.trivial_apply] at hx hy ⊢
          rw [hx, hy]
  basis := Module.Basis.singleton Unit ℝ
  scalarActivation := fun x ↦ x ^ 3
  activation_equivariant := fun _ _ ↦ rfl

private noncomputable def exampleOrthogonalLayer1 (n : ℕ) :
    EquivariantLayer
      (Representation.trivial ℝ (Matrix.orthogonalGroup (Fin n) ℝ) ℝ)
      (Representation.trivial ℝ (Matrix.orthogonalGroup (Fin n) ℝ) ℝ) Unit where
  linearMap := Representation.IntertwiningMap.id _
  basis := Module.Basis.singleton Unit ℝ
  scalarActivation := fun x ↦ x ^ 3
  activation_equivariant := fun _ _ ↦ rfl

/-- Concrete two-layer nonlinear `$O(n)$-equivariant` (and `$O(n)$-invariant`) neural network
`(ℝ^n)^{⊗ 2} → ℝ → ℝ` with cubic activation `x ↦ x ^ 3` at both layers, witnessing non-vacuity of
`EquivariantLayer` and `EquivariantNeuralNetwork` on `Matrix.orthogonalGroup (Fin n) ℝ`. -/
noncomputable def exampleOrthogonalTwoLayerNet (n : ℕ) :
    EquivariantNeuralNetwork.{0, 0} (Matrix.orthogonalGroup (Fin n) ℝ) 2 where
  V := exampleOrthogonalNetSpace n
  instAddCommGroup
    | ⟨0, _⟩ => inferInstanceAs (AddCommGroup (⨂[ℝ]^2 (Fin n → ℝ)))
    | ⟨1, _⟩ => inferInstanceAs (AddCommGroup ℝ)
    | ⟨2, _⟩ => inferInstanceAs (AddCommGroup ℝ)
  instModule
    | ⟨0, _⟩ => inferInstanceAs (Module ℝ (⨂[ℝ]^2 (Fin n → ℝ)))
    | ⟨1, _⟩ => inferInstanceAs (Module ℝ ℝ)
    | ⟨2, _⟩ => inferInstanceAs (Module ℝ ℝ)
  ρ
    | ⟨0, _⟩ => orthogonalTensorRep n 2
    | ⟨1, _⟩ => Representation.trivial ℝ (Matrix.orthogonalGroup (Fin n) ℝ) ℝ
    | ⟨2, _⟩ => Representation.trivial ℝ (Matrix.orthogonalGroup (Fin n) ℝ) ℝ
  ι := fun _ ↦ Unit
  instFinite := fun _ ↦ inferInstance
  layers
    | ⟨0, _⟩ => exampleOrthogonalLayer0 n
    | ⟨1, _⟩ => exampleOrthogonalLayer1 n

end Papers.arxiv_2212_08630
