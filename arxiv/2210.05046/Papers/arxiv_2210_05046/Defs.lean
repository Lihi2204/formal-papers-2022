module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darshan Gadginmath, Vishaal Krishnan,
   Fabio Pasqualetti, "Data-Driven Feedback Linearization using the Koopman Generator",
   arXiv:2210.05046 (v1), https://arxiv.org/abs/2210.05046. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Core Definitions for Data-Driven Feedback Linearization via the Koopman Generator

This module formalizes the foundational operator-theoretic, differential-geometric, dynamical,
and data-driven least-squares definitions for `arXiv:2210.05046v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.05046».IsInvariantSubspace`,
  `Papers.«arxiv-2210.05046».IsLocallyNilpotentWithIndex`,
  `Papers.«arxiv-2210.05046».cyclicSubspace`,
  `Papers.«arxiv-2210.05046».IsCyclicSubspace`,
  `Papers.«arxiv-2210.05046».IsGateauxStableSubspace`: operator-invariant subspaces, local
  nilpotency with index `r`, cyclic subspaces, and Gâteaux-stable subspaces.
* `Papers.«arxiv-2210.05046».linearIndependent_of_isLocallyNilpotentWithIndex`,
  `Papers.«arxiv-2210.05046».isInvariantSubspace_cyclicSubspace_of_pow_eq_zero`,
  `Papers.«arxiv-2210.05046».finrank_cyclicSubspace_eq`: linear independence, invariance, and
  dimension of locally nilpotent cyclic subspaces.
* `Papers.«arxiv-2210.05046».IsAutonomousFlowOn`, `Papers.«arxiv-2210.05046».lieDeriv`,
  `Papers.«arxiv-2210.05046».koopmanGenOn`, `Papers.«arxiv-2210.05046».adVecField`,
  `Papers.«arxiv-2210.05046».controlAffineSys`, `Papers.«arxiv-2210.05046».closedLoopField`,
  `Papers.«arxiv-2210.05046».koopmanOp`, `Papers.«arxiv-2210.05046».HasKoopmanGeneratorL2`:
  autonomous flows, Lie derivatives, local Koopman generator endomorphisms, iterated adjoint
  vector fields, control-affine dynamics, Koopman operators, and `L²` infinitesimal generators.
* `Papers.«arxiv-2210.05046».HasRelativeDegreeOn`,
  `Papers.«arxiv-2210.05046».IsFeedbackStableCyclicOn`,
  `Papers.«arxiv-2210.05046».stateTransform`, `Papers.«arxiv-2210.05046».linearizingAlpha`,
  `Papers.«arxiv-2210.05046».linearizingBeta`, `Papers.«arxiv-2210.05046».brunovskyA`,
  `Papers.«arxiv-2210.05046».brunovskyB`, `Papers.«arxiv-2210.05046».brunovskyBVec`: relative
  degree, linearizing state/control transformations, and Brunovsky canonical matrices.
* `Papers.«arxiv-2210.05046».invCtrlZeta`, `Papers.«arxiv-2210.05046».invCtrlEta`,
  `Papers.«arxiv-2210.05046».recCtrlAlpha`, `Papers.«arxiv-2210.05046».recCtrlBeta`,
  `Papers.«arxiv-2210.05046».khatriRaoRowScale`, `Papers.«arxiv-2210.05046».ioflRegressor`,
  `Papers.«arxiv-2210.05046».ioflCost`, `Papers.«arxiv-2210.05046».fullStateFiniteDiffCost`,
  `Papers.«arxiv-2210.05046».fullStateDerivCost`, `Papers.«arxiv-2210.05046».singleStepIOFL`,
  `Papers.«arxiv-2210.05046».singleStepFullState`: dictionary matrices, least-squares objective
  functions, and single-step Moore–Penrose estimators.

## Source correspondence

* `main_2.tex` (`arXiv:2210.05046v1`):
  - Section II Preliminaries (lines 397–413): `IsInvariantSubspace`,
    `IsLocallyNilpotentWithIndex`, `cyclicSubspace`, `IsCyclicSubspace`,
    `IsGateauxStableSubspace`, `adVecField`.
  - Subsection II-A (`\label{lemma:Koopman-lieder}`, lines 421–526): `IsAutonomousFlowOn`,
    `lieDeriv`, `koopmanGenOn`, `controlAffineSys`, `closedLoopField`, `koopmanOp`,
    `HasKoopmanGeneratorL2`.
  - Subsection II-B (`\label{eqn:FL-transform}`, `\label{eqn:lin-sys-FL}`, lines 527–569) and
    Subsection III-A (`\label{thm:Koopman-nilpotent}`, lines 788–813): `HasRelativeDegreeOn`,
    `IsFeedbackStableCyclicOn`, `stateTransform`, `linearizingAlpha`, `linearizingBeta`,
    `brunovskyA`, `brunovskyB`, `brunovskyBVec`.
  - Subsection III-B (`\label{subsect:fl}`, `\label{prob:optim-main}`,
    `\label{prob:optim-iofl}`, `\label{thm:state_io-fl}`, `\label{eqn:iofl-LSsolution}`,
    lines 861–1055): `invCtrlZeta`, `invCtrlEta`, `recCtrlAlpha`, `recCtrlBeta`,
    `khatriRaoRowScale`, `ioflRegressor`, `ioflCost`, `fullStateFiniteDiffCost`,
    `fullStateDerivCost`, `singleStepIOFL`, `singleStepFullState`.

-/

public section

namespace Papers.arxiv_2210_05046

open Set Filter Matrix
open scoped Topology ContDiff

/-! ### 1. Operator-theoretic definitions and cyclic subspace structure -/

section OperatorTheory

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A submodule `W` of a real vector space `V` is invariant under a linear endomorphism `T` if
`T(W) ⊆ W`. -/
def IsInvariantSubspace (T : Module.End ℝ V) (W : Submodule ℝ V) : Prop :=
  W.map T ≤ W

theorem isInvariantSubspace_def (T : Module.End ℝ V) (W : Submodule ℝ V) :
    IsInvariantSubspace T W ↔ W.map T ≤ W := by rfl

@[simp, grind =]
theorem isInvariantSubspace_iff {T : Module.End ℝ V} {W : Submodule ℝ V} :
    IsInvariantSubspace T W ↔ ∀ w ∈ W, T w ∈ W := by
  exact Submodule.map_le_iff_le_comap

/-- A linear endomorphism `T` is locally nilpotent with index `r` at `v` if `(T ^ k) v ≠ 0` for
every `k < r` and `(T ^ r) v = 0`. -/
def IsLocallyNilpotentWithIndex (T : Module.End ℝ V) (r : ℕ) (v : V) : Prop :=
  (∀ k < r, (T ^ k) v ≠ 0) ∧ (T ^ r) v = 0

theorem isLocallyNilpotentWithIndex_def (T : Module.End ℝ V) (r : ℕ) (v : V) :
    IsLocallyNilpotentWithIndex T r v ↔ (∀ k < r, (T ^ k) v ≠ 0) ∧ (T ^ r) v = 0 := by rfl

@[simp, grind =]
theorem isLocallyNilpotentWithIndex_iff {T : Module.End ℝ V} {r : ℕ} {v : V} :
    IsLocallyNilpotentWithIndex T r v ↔ (∀ k < r, (T ^ k) v ≠ 0) ∧ (T ^ r) v = 0 := by rfl

/-- The `r`-step Krylov/cyclic subspace spanned by `{v, T v, ..., (T ^ (r - 1)) v}`. -/
def cyclicSubspace (T : Module.End ℝ V) (r : ℕ) (v : V) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range fun k : Fin r ↦ (T ^ (k : ℕ)) v)

theorem cyclicSubspace_def (T : Module.End ℝ V) (r : ℕ) (v : V) :
    cyclicSubspace T r v = Submodule.span ℝ (Set.range fun k : Fin r ↦ (T ^ (k : ℕ)) v) := by
  rfl

/-- Every iterate `(T ^ k) v` with `k < r` belongs to `cyclicSubspace T r v`. -/
theorem pow_mem_cyclicSubspace {T : Module.End ℝ V} {r : ℕ} {v : V} {k : ℕ} (hk : k < r) :
    (T ^ k) v ∈ cyclicSubspace T r v := by
  exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩

/-- Coordinate expansion of membership in `cyclicSubspace T r v`. -/
theorem mem_cyclicSubspace_iff {T : Module.End ℝ V} {r : ℕ} {v : V} {w : V} :
    w ∈ cyclicSubspace T r v ↔ ∃ c : Fin r → ℝ, ∑ k : Fin r, c k • (T ^ (k : ℕ)) v = w := by
  exact Submodule.mem_span_range_iff_exists_fun ℝ

/-- The `r`-step orbit `(k : Fin r) ↦ (T ^ k) v` forms a `T`-cyclic basis when it is linearly
independent over `ℝ`. -/
def IsCyclicSubspace (T : Module.End ℝ V) (r : ℕ) (v : V) : Prop :=
  LinearIndependent ℝ (fun k : Fin r ↦ (T ^ (k : ℕ)) v)

theorem isCyclicSubspace_def (T : Module.End ℝ V) (r : ℕ) (v : V) :
    IsCyclicSubspace T r v ↔ LinearIndependent ℝ (fun k : Fin r ↦ (T ^ (k : ℕ)) v) := by rfl

@[simp, grind =]
theorem isCyclicSubspace_iff {T : Module.End ℝ V} {r : ℕ} {v : V} :
    IsCyclicSubspace T r v ↔ LinearIndependent ℝ (fun k : Fin r ↦ (T ^ (k : ℕ)) v) := by rfl

private lemma end_pow_eq_zero_of_ge {T : Module.End ℝ V} {r n : ℕ} {v : V}
    (hr : (T ^ r) v = 0) (hn : r ≤ n) : (T ^ n) v = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, pow_add, mul_apply_eq_comp, hr, map_zero]

/-- If `T` is locally nilpotent with index `r` at `v`, then `{v, T v, ..., (T ^ (r - 1)) v}` is
linearly independent over `ℝ`. -/
theorem linearIndependent_of_isLocallyNilpotentWithIndex {T : Module.End ℝ V} {r : ℕ} {v : V}
    (h : IsLocallyNilpotentWithIndex T r v) :
    LinearIndependent ℝ (fun k : Fin r ↦ (T ^ (k : ℕ)) v) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  by_contra hk
  have hex : ∃ m : ℕ, ∃ hm : m < r, c ⟨m, hm⟩ ≠ 0 := ⟨k.1, k.2, hk⟩
  let m₀ := Nat.find hex
  obtain ⟨hm₀, hcm₀⟩ := Nat.find_spec hex
  have hmin : ∀ j : Fin r, (j : ℕ) < m₀ → c j = 0 := by
    intro j hj
    by_contra hcj
    exact Nat.find_min hex hj ⟨j.2, hcj⟩
  have happly : (T ^ (r - 1 - m₀)) (∑ j : Fin r, c j • (T ^ (j : ℕ)) v) = 0 := by
    rw [hc, map_zero]
  rw [map_sum] at happly
  have hsingle :
      ∑ j : Fin r, (T ^ (r - 1 - m₀)) (c j • (T ^ (j : ℕ)) v) =
        c ⟨m₀, hm₀⟩ • (T ^ (r - 1)) v := by
    rw [Finset.sum_eq_single ⟨m₀, hm₀⟩]
    · rw [map_smul, ← mul_apply_eq_comp, ← pow_add]
      have heq : r - 1 - m₀ + m₀ = r - 1 := by omega
      rw [heq]
    · intro j _ hjne
      rw [map_smul, ← mul_apply_eq_comp, ← pow_add]
      have hjne' : (j : ℕ) ≠ m₀ := fun hval ↦ hjne (Fin.ext hval)
      rcases lt_or_gt_of_ne hjne' with hjlt | hjgt
      · rw [hmin j hjlt, zero_smul]
      · rw [end_pow_eq_zero_of_ge h.2 (by omega), smul_zero]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  rw [hsingle, smul_eq_zero] at happly
  rcases happly with hzero | hvzero
  · exact hcm₀ hzero
  · exact h.1 (r - 1) (by omega) hvzero

/-- Local nilpotency with index `r` at `v` implies `IsCyclicSubspace T r v`. -/
theorem IsLocallyNilpotentWithIndex.isCyclicSubspace {T : Module.End ℝ V} {r : ℕ} {v : V}
    (h : IsLocallyNilpotentWithIndex T r v) : IsCyclicSubspace T r v :=
  linearIndependent_of_isLocallyNilpotentWithIndex h

/-- If `(T ^ r) v = 0`, then `cyclicSubspace T r v` is `T`-invariant. -/
theorem isInvariantSubspace_cyclicSubspace_of_pow_eq_zero {T : Module.End ℝ V} {r : ℕ} {v : V}
    (hr : (T ^ r) v = 0) : IsInvariantSubspace T (cyclicSubspace T r v) := by
  rw [isInvariantSubspace_def, cyclicSubspace_def, Submodule.map_span_le]
  rintro _ ⟨k, rfl⟩
  have hsucc : T ((T ^ (k : ℕ)) v) = (T ^ ((k : ℕ) + 1)) v := by
    rw [pow_succ', mul_apply_eq_comp]
  change T ((T ^ (k : ℕ)) v) ∈ Submodule.span ℝ (Set.range fun j : Fin r ↦ (T ^ (j : ℕ)) v)
  rw [hsucc]
  rcases lt_or_eq_of_le (Nat.add_one_le_of_lt k.2) with hlt | heq
  · exact Submodule.subset_span ⟨⟨(k : ℕ) + 1, hlt⟩, rfl⟩
  · rw [heq, hr]
    exact Submodule.zero_mem _

/-- If `T` is locally nilpotent with index `r` at `v`, then `cyclicSubspace T r v` has
dimension `r`. -/
theorem finrank_cyclicSubspace_eq {T : Module.End ℝ V} {r : ℕ} {v : V}
    (h : IsLocallyNilpotentWithIndex T r v) :
    Module.finrank ℝ (cyclicSubspace T r v) = r := by
  rw [cyclicSubspace_def, finrank_span_eq_card (linearIndependent_of_isLocallyNilpotentWithIndex h),
    Fintype.card_fin]

end OperatorTheory

section GateauxStable

variable {P W₀ : Type*} [SeminormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]

/-- A subset `S ⊆ P` is a Gâteaux-stable subset of `T : P → W₀` along perturbation direction
`η : P` if `T` is Gâteaux differentiable at every `w ∈ S` with vanishing Gâteaux derivative
along `η`. -/
def IsGateauxStableSubspace (T : P → W₀) (S : Set P) (η : P) : Prop :=
  ∀ w ∈ S, GateauxDifferentiableAt ℝ T w ∧ gateauxDeriv ℝ T w η = 0

theorem isGateauxStableSubspace_def (T : P → W₀) (S : Set P) (η : P) :
    IsGateauxStableSubspace T S η ↔
      ∀ w ∈ S, GateauxDifferentiableAt ℝ T w ∧ gateauxDeriv ℝ T w η = 0 := by rfl

@[simp, grind =]
theorem isGateauxStableSubspace_iff {T : P → W₀} {S : Set P} {η : P} :
    IsGateauxStableSubspace T S η ↔
      ∀ w ∈ S, GateauxDifferentiableAt ℝ T w ∧ gateauxDeriv ℝ T w η = 0 := by rfl

end GateauxStable

/-! ### 2. Autonomous flows, Lie derivatives, and Koopman generators -/

section FlowComposition

variable {E : Type*}

/-- The Koopman composition operator `(K_t φ)(x) = φ(s(x, t))` associated with a flow `s`. -/
def koopmanOp (s : E → ℝ → E) (t : ℝ) (φ : E → ℝ) (x : E) : ℝ :=
  φ (s x t)

theorem koopmanOp_def (s : E → ℝ → E) (t : ℝ) :
    koopmanOp s t = fun φ x ↦ φ (s x t) := by rfl

@[simp, grind =]
theorem koopmanOp_apply (s : E → ℝ → E) (t : ℝ) (φ : E → ℝ) (x : E) :
    koopmanOp s t φ x = φ (s x t) := by rfl

private noncomputable def extZero (U : Set E) (φ : U → ℝ) (x : E) : ℝ := by
  classical exact if hx : x ∈ U then φ ⟨x, hx⟩ else 0

private lemma extZero_zero (U : Set E) : extZero U 0 = 0 := by
  ext x
  simp [extZero]

private lemma extZero_add (U : Set E) (φ ψ : U → ℝ) :
    extZero U (φ + ψ) = extZero U φ + extZero U ψ := by
  ext x
  dsimp [extZero]
  split_ifs <;> simp

private lemma extZero_smul (U : Set E) (c : ℝ) (φ : U → ℝ) :
    extZero U (c • φ) = c • extZero U φ := by
  ext x
  dsimp [extZero]
  split_ifs <;> simp

end FlowComposition

section DynamicsAndKoopman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `s : E → ℝ → E` is a forward autonomous flow of vector field `f` on `X ⊆ E` if for every
initial state `x ∈ X`, `s x 0 = x`, `s x t ∈ X` for all `t ≥ 0`, and `t ↦ s x t` has derivative
within `[0, ∞)` equal to `f (s x t)` at every `t ≥ 0`. -/
def IsAutonomousFlowOn (f : E → E) (X : Set E) (s : E → ℝ → E) : Prop :=
  ∀ x ∈ X, s x 0 = x ∧ (∀ t : ℝ, 0 ≤ t → s x t ∈ X) ∧
    ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (s x) (f (s x t)) (Set.Ici 0) t

theorem isAutonomousFlowOn_def (f : E → E) (X : Set E) (s : E → ℝ → E) :
    IsAutonomousFlowOn f X s ↔
      ∀ x ∈ X, s x 0 = x ∧ (∀ t : ℝ, 0 ≤ t → s x t ∈ X) ∧
        ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (s x) (f (s x t)) (Set.Ici 0) t := by rfl

@[simp, grind =]
theorem isAutonomousFlowOn_iff {f : E → E} {X : Set E} {s : E → ℝ → E} :
    IsAutonomousFlowOn f X s ↔
      ∀ x ∈ X, s x 0 = x ∧ (∀ t : ℝ, 0 ≤ t → s x t ∈ X) ∧
        ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (s x) (f (s x t)) (Set.Ici 0) t := by rfl

/-- At `t = 0`, the Koopman operator of an autonomous flow on `X` acts as the identity on `X`. -/
theorem koopmanOp_zero_of_flow {f : E → E} {X : Set E} {s : E → ℝ → E}
    (hs : IsAutonomousFlowOn f X s) (φ : E → ℝ) {x : E} (hx : x ∈ X) :
    koopmanOp s 0 φ x = φ x := by
  rw [koopmanOp_apply, (hs x hx).1]

/-- The Lie derivative `L_f φ` of a scalar observable `φ : E → ℝ` along a vector field
`f : E → E`. -/
noncomputable def lieDeriv (f : E → E) (φ : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ φ x (f x)

theorem lieDeriv_def (f : E → E) :
    lieDeriv f = fun φ x ↦ fderiv ℝ φ x (f x) := by rfl

@[simp, grind =]
theorem lieDeriv_apply (f : E → E) (φ : E → ℝ) (x : E) :
    lieDeriv f φ x = fderiv ℝ φ x (f x) := by rfl

/-- Lie derivative along the zero vector field vanishes. -/
theorem lieDeriv_zero_left (φ : E → ℝ) (x : E) :
    lieDeriv (0 : E → E) φ x = 0 := by simp

/-- Lie derivative of the zero observable vanishes. -/
theorem lieDeriv_zero_right (f : E → E) (x : E) :
    lieDeriv f (0 : E → ℝ) x = 0 := by simp

/-- Lie derivative of a constant observable vanishes. -/
theorem lieDeriv_const (f : E → E) (c : ℝ) (x : E) :
    lieDeriv f (fun _ ↦ c) x = 0 := by simp

/-- Additivity of `lieDeriv` in the observable at points of differentiability. -/
theorem lieDeriv_add_right (f : E → E) {φ ψ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    lieDeriv f (φ + ψ) x = lieDeriv f φ x + lieDeriv f ψ x := by
  simp [fderiv_add hφ hψ]

/-- Scalar homogeneity of `lieDeriv` in the observable. -/
theorem lieDeriv_smul_right (f : E → E) (c : ℝ) (φ : E → ℝ) (x : E) :
    lieDeriv f (c • φ) x = c * lieDeriv f φ x := by
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases hφ : DifferentiableAt ℝ φ x
    · simp [fderiv_const_smul hφ]
    · have hcφ : ¬ DifferentiableAt ℝ (c • φ) x := fun hd ↦
        hφ ((inv_smul_smul₀ hc φ) ▸ hd.const_smul c⁻¹)
      simp [fderiv_zero_of_not_differentiableAt hφ, fderiv_zero_of_not_differentiableAt hcφ]

/-- Additivity of `lieDeriv` in the vector field. -/
theorem lieDeriv_add_left (f₁ f₂ : E → E) (φ : E → ℝ) (x : E) :
    lieDeriv (f₁ + f₂) φ x = lieDeriv f₁ φ x + lieDeriv f₂ φ x := by
  simp [map_add]

/-- Pointwise scalar-function linearity of `lieDeriv` in the vector field. -/
theorem lieDeriv_smul_left (k : E → ℝ) (f : E → E) (φ : E → ℝ) (x : E) :
    lieDeriv (fun y ↦ k y • f y) φ x = k x * lieDeriv f φ x := by
  simp [map_smul]

/-- Commutator identity `L_{[f, g]} φ = L_f (L_g φ) - L_g (L_f φ)` for `C²` observables and
differentiable vector fields. -/
theorem lieDeriv_lieBracket {f g : E → E} {φ : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    lieDeriv (VectorField.lieBracket ℝ f g) φ x =
      lieDeriv f (lieDeriv g φ) x - lieDeriv g (lieDeriv f φ) x := by
  simpa [lieDeriv_def] using VectorField.fderiv_apply_lieBracket hφ (by simp) hf hg

/-- Zero-fold iterate of `lieDeriv f`. -/
theorem lieDeriv_iterate_zero (f : E → E) (φ : E → ℝ) :
    (lieDeriv f)^[0] φ = φ := by rfl

/-- Successor iterate identity `(L_f)^{k+1} φ = L_f ((L_f)^k φ)`. -/
theorem lieDeriv_iterate_succ (f : E → E) (k : ℕ) (φ : E → ℝ) :
    (lieDeriv f)^[k + 1] φ = lieDeriv f ((lieDeriv f)^[k] φ) := by
  exact Function.iterate_succ_apply' (lieDeriv f) k φ

/-- Pointwise successor iterate identity for `lieDeriv f`. -/
theorem lieDeriv_iterate_succ_apply (f : E → E) (k : ℕ) (φ : E → ℝ) (x : E) :
    (lieDeriv f)^[k + 1] φ x = lieDeriv f ((lieDeriv f)^[k] φ) x := by
  exact congrFun (lieDeriv_iterate_succ f k φ) x

private def diffAtSubmodule (U : Set E) (y : E) : Submodule ℝ (U → ℝ) where
  carrier := {φ : U → ℝ | DifferentiableAt ℝ (extZero U φ) y}
  zero_mem' := by
    change DifferentiableAt ℝ (extZero U 0) y
    rw [extZero_zero]
    exact differentiableAt_const 0
  add_mem' {φ ψ} hφ hψ := by
    change DifferentiableAt ℝ (extZero U (φ + ψ)) y
    rw [extZero_add]
    exact hφ.add hψ
  smul_mem' c {φ} hφ := by
    change DifferentiableAt ℝ (extZero U (c • φ)) y
    rw [extZero_smul]
    exact hφ.const_smul c

private noncomputable def fderivOnSubmodule (U : Set E) (y : E) :
    diffAtSubmodule U y →ₗ[ℝ] (E →L[ℝ] ℝ) where
  toFun φ := fderiv ℝ (extZero U φ.1) y
  map_add' φ ψ := by
    change fderiv ℝ (extZero U (φ.1 + ψ.1)) y =
      fderiv ℝ (extZero U φ.1) y + fderiv ℝ (extZero U ψ.1) y
    rw [extZero_add]
    exact fderiv_add φ.2 ψ.2
  map_smul' c φ := by
    change fderiv ℝ (extZero U (c • φ.1)) y = c • fderiv ℝ (extZero U φ.1) y
    rw [extZero_smul]
    exact fderiv_const_smul φ.2 c

private noncomputable def linearFDerivAt (U : Set E) (y : E) :
    (U → ℝ) →ₗ[ℝ] (E →L[ℝ] ℝ) :=
  (LinearMap.exists_extend (fderivOnSubmodule U y)).choose

private lemma linearFDerivAt_eq_fderiv {U : Set E} {y : E} {φ : U → ℝ}
    (hφ : DifferentiableAt ℝ (extZero U φ) y) :
    linearFDerivAt U y φ = fderiv ℝ (extZero U φ) y :=
  DFunLike.congr_fun (LinearMap.exists_extend (fderivOnSubmodule U y)).choose_spec ⟨φ, hφ⟩

/-- The local Lie/Koopman generator as a genuine `ℝ`-linear endomorphism of `U → ℝ`, agreeing
with the Fréchet Lie derivative `(fderiv ℝ h x) (f x)` on domain restrictions `U.domRestrict h`
of differentiable observables when `U` is open. -/
noncomputable def koopmanGenOn (f : E → E) (U : Set E) : Module.End ℝ (U → ℝ) where
  toFun φ x := linearFDerivAt U x.1 φ (f x.1)
  map_add' φ ψ := by ext x; simp [map_add]
  map_smul' c φ := by ext x; simp [map_smul]

/-- The local Koopman generator along the zero vector field is zero. -/
@[simp]
theorem koopmanGenOn_zero_left (U : Set E) :
    koopmanGenOn (0 : E → E) U = 0 := by
  ext φ x
  simp [koopmanGenOn]

/-- Additivity of `koopmanGenOn` in the vector field. -/
theorem koopmanGenOn_add_left (f g : E → E) (U : Set E) :
    koopmanGenOn (f + g) U = koopmanGenOn f U + koopmanGenOn g U := by
  ext φ x
  simp [koopmanGenOn, map_add]

/-- Pointwise scalar-function linearity of `koopmanGenOn` in the vector field. -/
theorem koopmanGenOn_smul_left (α : E → ℝ) (g : E → E) (U : Set E) (φ : U → ℝ) (x : U) :
    koopmanGenOn (fun y ↦ α y • g y) U φ x = α x.1 * koopmanGenOn g U φ x := by
  simp [koopmanGenOn, map_smul]

/-- Closed-loop affine decomposition `L_{f + α g} φ = L_f φ + α L_g φ` for `koopmanGenOn`. -/
theorem koopmanGenOn_add_smul (f g : E → E) (α : E → ℝ) (U : Set E) (φ : U → ℝ) (x : U) :
    koopmanGenOn (fun y ↦ f y + α y • g y) U φ x =
      koopmanGenOn f U φ x + α x.1 * koopmanGenOn g U φ x := by
  simp [koopmanGenOn, map_add, map_smul]

/-- On an open set `U`, `koopmanGenOn f U` evaluates on `U.domRestrict h` to `lieDeriv f h` at
every point where `h` is differentiable. -/
theorem koopmanGenOn_restrict_apply (f : E → E) {U : Set E} (hU : IsOpen U) {h : E → ℝ}
    (x : U) (hh : DifferentiableAt ℝ h x.1) :
    koopmanGenOn f U (U.domRestrict h) x = lieDeriv f h x.1 := by
  have hev : extZero U (U.domRestrict h) =ᶠ[𝓝 x.1] h := by
    filter_upwards [hU.mem_nhds x.2] with y hy
    simp [extZero, hy]
  have hdiff : DifferentiableAt ℝ (extZero U (U.domRestrict h)) x.1 :=
    hh.congr_of_eventuallyEq hev
  change linearFDerivAt U x.1 (U.domRestrict h) (f x.1) = fderiv ℝ h x.1 (f x.1)
  rw [linearFDerivAt_eq_fderiv hdiff, hev.fderiv_eq]

/-- Function-level identity `koopmanGenOn f U (U.domRestrict h) = U.domRestrict (lieDeriv f h)`
on an open set `U` when `h` is differentiable on `U`. -/
theorem koopmanGenOn_restrict_eq (f : E → E) {U : Set E} (hU : IsOpen U) {h : E → ℝ}
    (hh : DifferentiableOn ℝ h U) :
    koopmanGenOn f U (U.domRestrict h) = U.domRestrict (lieDeriv f h) := by
  ext x
  exact koopmanGenOn_restrict_apply f hU x (hh.differentiableAt (hU.mem_nhds x.2))

/-- On an open set `U`, the `k`-th operator power `(koopmanGenOn f U) ^ k` agrees on
`U.domRestrict h` with `U.domRestrict ((lieDeriv f)^[k] h)` whenever the first `k` Lie iterates
are differentiable on `U`. -/
theorem koopmanGenOn_pow_restrict (f : E → E) {U : Set E} (hU : IsOpen U) {h : E → ℝ}
    {k : ℕ} (hh : ∀ j < k, DifferentiableOn ℝ ((lieDeriv f)^[j] h) U) :
    ((koopmanGenOn f U) ^ k) (U.domRestrict h) = U.domRestrict ((lieDeriv f)^[k] h) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih (fun j hj ↦ hh j (Nat.lt_succ_of_lt hj)),
      koopmanGenOn_restrict_eq f hU (hh k (Nat.lt_succ_self k)), ← lieDeriv_iterate_succ]

/-- Smoothness propagation for `lieDeriv`: if `f` is `C^n` on an open set `U` and `h` is
`C^{n+1}` on `U`, then `lieDeriv f h` is `C^n` on `U`. -/
theorem contDiffOn_lieDeriv {U : Set E} (hU : IsOpen U) {n : ℕ∞} {f : E → E} {h : E → ℝ}
    (hf : ContDiffOn ℝ n f U) (hh : ContDiffOn ℝ (n + 1) h U) :
    ContDiffOn ℝ n (lieDeriv f h) U := by
  have hfd : ContDiffOn ℝ n (fderivWithin ℝ h U) U :=
    hh.fderivWithin hU.uniqueDiffOn (le_refl _)
  have hclm : ContDiffOn ℝ n (fun x ↦ fderivWithin ℝ h U x (f x)) U :=
    hfd.clm_apply hf
  refine hclm.congr fun x hx ↦ ?_
  simp [lieDeriv_apply, fderivWithin_of_isOpen hU hx]

/-- Iterated `C^m` smoothness of `(lieDeriv f)^[j] h` on an open set `U`. -/
theorem contDiffOn_lieDeriv_iterate {U : Set E} (hU : IsOpen U) {f : E → E} {h : E → ℝ}
    (m j : ℕ) (hf : ContDiffOn ℝ (m + j - 1 : ℕ) f U) (hh : ContDiffOn ℝ (m + j : ℕ) h U) :
    ContDiffOn ℝ (m : ℕ) ((lieDeriv f)^[j] h) U := by
  induction j generalizing m with
  | zero => simpa using hh
  | succ j ih =>
    rw [lieDeriv_iterate_succ]
    have hf_inner : ContDiffOn ℝ ((m + 1) + j - 1 : ℕ) f U := by
      refine hf.of_le ?_; norm_cast; omega
    have hh_inner : ContDiffOn ℝ ((m + 1) + j : ℕ) h U := by
      refine hh.of_le ?_; norm_cast; omega
    have hprev : ContDiffOn ℝ ((m : ℕ∞) + 1) ((lieDeriv f)^[j] h) U := by
      simpa using ih (m + 1) hf_inner hh_inner
    have hf_outer : ContDiffOn ℝ (m : ℕ) f U := by
      refine hf.of_le ?_; norm_cast; omega
    exact contDiffOn_lieDeriv hU hf_outer hprev

/-- `C^k` convenience form of `koopmanGenOn_pow_restrict` on an open set `U`. -/
theorem koopmanGenOn_pow_restrict_of_contDiffOn (f : E → E) {U : Set E} (hU : IsOpen U)
    {h : E → ℝ} {k : ℕ} (hf : ContDiffOn ℝ (k - 1 : ℕ) f U) (hh : ContDiffOn ℝ (k : ℕ) h U) :
    ((koopmanGenOn f U) ^ k) (U.domRestrict h) = U.domRestrict ((lieDeriv f)^[k] h) := by
  refine koopmanGenOn_pow_restrict f hU fun j hj ↦ ?_
  have h1 : ContDiffOn ℝ (1 : ℕ) ((lieDeriv f)^[j] h) U := by
    refine contDiffOn_lieDeriv_iterate hU 1 j (hf.of_le ?_) (hh.of_le ?_) <;>
    · norm_cast; omega
  exact h1.differentiableOn one_ne_zero

/-- Iterated Lie-bracket adjoint `ad_f^k g` of vector fields `f, g : E → E`. -/
noncomputable def adVecField (f g : E → E) : ℕ → E → E
  | 0 => g
  | k + 1 => VectorField.lieBracket ℝ f (adVecField f g k)

@[simp, grind =]
theorem adVecField_zero (f g : E → E) : adVecField f g 0 = g := by rfl

@[simp, grind =]
theorem adVecField_succ (f g : E → E) (k : ℕ) :
    adVecField f g (k + 1) = VectorField.lieBracket ℝ f (adVecField f g k) := by rfl

/-- Characterization of `adVecField` as iterated application of `VectorField.lieBracket ℝ f`. -/
theorem adVecField_def (f g : E → E) (k : ℕ) :
    adVecField f g k = (VectorField.lieBracket ℝ f)^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adVecField_succ, ih, Function.iterate_succ_apply']

/-- Single-input control-affine vector field `f(x) + u • g(x)`. -/
def controlAffineSys (f g : E → E) (x : E) (u : ℝ) : E :=
  f x + u • g x

theorem controlAffineSys_def (f g : E → E) :
    controlAffineSys f g = fun x u ↦ f x + u • g x := by rfl

@[simp, grind =]
theorem controlAffineSys_apply (f g : E → E) (x : E) (u : ℝ) :
    controlAffineSys f g x u = f x + u • g x := by rfl

/-- Closed-loop autonomous vector field `f(x) + α(x) • g(x)` under state feedback `u = α(x)`. -/
def closedLoopField (f g : E → E) (α : E → ℝ) (x : E) : E :=
  f x + α x • g x

theorem closedLoopField_def (f g : E → E) (α : E → ℝ) :
    closedLoopField f g α = fun x ↦ f x + α x • g x := by rfl

@[simp, grind =]
theorem closedLoopField_apply (f g : E → E) (α : E → ℝ) (x : E) :
    closedLoopField f g α x = f x + α x • g x := by rfl

/-- Lie derivative along `closedLoopField f g α` decomposes as `L_f φ + α L_g φ`. -/
theorem lieDeriv_closedLoopField (f g : E → E) (α : E → ℝ) (φ : E → ℝ) (x : E) :
    lieDeriv (closedLoopField f g α) φ x = lieDeriv f φ x + α x * lieDeriv g φ x := by
  simp [map_add, map_smul]

/-- Local Koopman generator along `closedLoopField f g α` decomposes as `L_f φ + α L_g φ`. -/
theorem koopmanGenOn_closedLoopField (f g : E → E) (α : E → ℝ) (U : Set E) (φ : U → ℝ)
    (x : U) :
    koopmanGenOn (closedLoopField f g α) U φ x =
      koopmanGenOn f U φ x + α x.1 * koopmanGenOn g U φ x :=
  koopmanGenOn_add_smul f g α U φ x

/-- Strong right-hand `L²(X)` differentiability of the Koopman family `{K_t}_{t ≥ 0}` at `t = 0`
with infinitesimal generator `Lφ` on a measurable domain `X ⊆ ℝ^n`. -/
def HasKoopmanGeneratorL2 {n : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (φ Lφ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MeasurableSet X ∧
    MeasureTheory.MemLp Lφ 2 (MeasureTheory.volume.restrict X) ∧
    (∀ᶠ h in 𝓝[>] (0 : ℝ),
      MeasureTheory.MemLp (fun x ↦ h⁻¹ * (koopmanOp s h φ x - koopmanOp s 0 φ x)) 2
        (MeasureTheory.volume.restrict X)) ∧
    Filter.Tendsto
      (fun h : ℝ ↦ MeasureTheory.eLpNorm
        (fun x ↦ h⁻¹ * (koopmanOp s h φ x - koopmanOp s 0 φ x) - Lφ x) 2
        (MeasureTheory.volume.restrict X))
      (𝓝[>] (0 : ℝ)) (𝓝 0)

theorem hasKoopmanGeneratorL2_def {n : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (φ Lφ : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasKoopmanGeneratorL2 s X φ Lφ ↔
      MeasurableSet X ∧
        MeasureTheory.MemLp Lφ 2 (MeasureTheory.volume.restrict X) ∧
        (∀ᶠ h in 𝓝[>] (0 : ℝ),
          MeasureTheory.MemLp (fun x ↦ h⁻¹ * (koopmanOp s h φ x - koopmanOp s 0 φ x)) 2
            (MeasureTheory.volume.restrict X)) ∧
        Filter.Tendsto
          (fun h : ℝ ↦ MeasureTheory.eLpNorm
            (fun x ↦ h⁻¹ * (koopmanOp s h φ x - koopmanOp s 0 φ x) - Lφ x) 2
            (MeasureTheory.volume.restrict X))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by rfl

@[simp, grind =]
theorem hasKoopmanGeneratorL2_iff {n : ℕ}
    {s : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {φ Lφ : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasKoopmanGeneratorL2 s X φ Lφ ↔
      MeasurableSet X ∧
        MeasureTheory.MemLp Lφ 2 (MeasureTheory.volume.restrict X) ∧
        (∀ᶠ h in 𝓝[>] (0 : ℝ),
          MeasureTheory.MemLp (fun x ↦ h⁻¹ * (koopmanOp s h φ x - koopmanOp s 0 φ x)) 2
            (MeasureTheory.volume.restrict X)) ∧
        Filter.Tendsto
          (fun h : ℝ ↦ MeasureTheory.eLpNorm
            (fun x ↦ h⁻¹ * (koopmanOp s h φ x - koopmanOp s 0 φ x) - Lφ x) 2
            (MeasureTheory.volume.restrict X))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by rfl

end DynamicsAndKoopman

/-! ### 3. Relative degree, feedback linearization, and Brunovsky canonical form -/

section FeedbackLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An observable `h : E → ℝ` has relative degree `r ≥ 1` on `X ⊆ E` for the control-affine
system `(f, g)` if `L_g (L_f^k h)(x) = 0` for all `k + 1 < r` and `L_g (L_f^{r-1} h)(x) ≠ 0`
for all `x ∈ X`. -/
def HasRelativeDegreeOn (f g : E → E) (X : Set E) (r : ℕ) (h : E → ℝ) : Prop :=
  1 ≤ r ∧ (∀ k, k + 1 < r → ∀ x ∈ X, lieDeriv g ((lieDeriv f)^[k] h) x = 0) ∧
    ∀ x ∈ X, lieDeriv g ((lieDeriv f)^[r - 1] h) x ≠ 0

theorem hasRelativeDegreeOn_def (f g : E → E) (X : Set E) (r : ℕ) (h : E → ℝ) :
    HasRelativeDegreeOn f g X r h ↔
      1 ≤ r ∧ (∀ k, k + 1 < r → ∀ x ∈ X, lieDeriv g ((lieDeriv f)^[k] h) x = 0) ∧
        ∀ x ∈ X, lieDeriv g ((lieDeriv f)^[r - 1] h) x ≠ 0 := by rfl

@[simp, grind =]
theorem hasRelativeDegreeOn_iff {f g : E → E} {X : Set E} {r : ℕ} {h : E → ℝ} :
    HasRelativeDegreeOn f g X r h ↔
      1 ≤ r ∧ (∀ k, k + 1 < r → ∀ x ∈ X, lieDeriv g ((lieDeriv f)^[k] h) x = 0) ∧
        ∀ x ∈ X, lieDeriv g ((lieDeriv f)^[r - 1] h) x ≠ 0 := by rfl

/-- Vanishing of lower-order control Lie derivatives `L_g (L_f^k h) = 0` on `X` for `k + 1 < r`,
making the first `r - 1` cyclic generators independent of the feedback law `α`. -/
def IsFeedbackStableCyclicOn (f g : E → E) (X : Set E) (r : ℕ) (h : E → ℝ) : Prop :=
  ∀ k, k + 1 < r → ∀ x ∈ X, lieDeriv g ((lieDeriv f)^[k] h) x = 0

theorem isFeedbackStableCyclicOn_def (f g : E → E) (X : Set E) (r : ℕ) (h : E → ℝ) :
    IsFeedbackStableCyclicOn f g X r h ↔
      ∀ k, k + 1 < r → ∀ x ∈ X, lieDeriv g ((lieDeriv f)^[k] h) x = 0 := by rfl

@[simp, grind =]
theorem isFeedbackStableCyclicOn_iff {f g : E → E} {X : Set E} {r : ℕ} {h : E → ℝ} :
    IsFeedbackStableCyclicOn f g X r h ↔
      ∀ k, k + 1 < r → ∀ x ∈ X, lieDeriv g ((lieDeriv f)^[k] h) x = 0 := by rfl

/-- Every relative-degree-`r` observable satisfies `IsFeedbackStableCyclicOn`. -/
theorem HasRelativeDegreeOn.isFeedbackStableCyclicOn {f g : E → E} {X : Set E} {r : ℕ}
    {h : E → ℝ} (hr : HasRelativeDegreeOn f g X r h) : IsFeedbackStableCyclicOn f g X r h :=
  hr.2.1

/-- Model-based feedback-linearizing state coordinate map
`H(x) = (h(x), L_f h(x), ..., L_f^{r-1} h(x))`. -/
noncomputable def stateTransform (f : E → E) (r : ℕ) (h : E → ℝ) (x : E) : Fin r → ℝ :=
  fun i ↦ (lieDeriv f)^[(i : ℕ)] h x

theorem stateTransform_def (f : E → E) (r : ℕ) (h : E → ℝ) :
    stateTransform f r h = fun (x : E) (i : Fin r) ↦ (lieDeriv f)^[(i : ℕ)] h x := by rfl

@[simp, grind =]
theorem stateTransform_apply (f : E → E) (r : ℕ) (h : E → ℝ) (x : E) (i : Fin r) :
    stateTransform f r h x i = (lieDeriv f)^[(i : ℕ)] h x := by rfl

/-- Model-based feedback-linearizing drift-cancellation term
`α(x) = -(L_g L_f^{r-1} h(x))⁻¹ * L_f^r h(x)`. -/
noncomputable def linearizingAlpha (f g : E → E) (r : ℕ) (h : E → ℝ) (x : E) : ℝ :=
  -(lieDeriv g ((lieDeriv f)^[r - 1] h) x)⁻¹ * (lieDeriv f)^[r] h x

theorem linearizingAlpha_def (f g : E → E) (r : ℕ) (h : E → ℝ) :
    linearizingAlpha f g r h =
      fun x ↦ -(lieDeriv g ((lieDeriv f)^[r - 1] h) x)⁻¹ * (lieDeriv f)^[r] h x := by rfl

@[simp, grind =]
theorem linearizingAlpha_apply (f g : E → E) (r : ℕ) (h : E → ℝ) (x : E) :
    linearizingAlpha f g r h x =
      -(lieDeriv g ((lieDeriv f)^[r - 1] h) x)⁻¹ * (lieDeriv f)^[r] h x := by rfl

/-- Model-based feedback-linearizing input-scaling term `β(x) = (L_g L_f^{r-1} h(x))⁻¹`. -/
noncomputable def linearizingBeta (f g : E → E) (r : ℕ) (h : E → ℝ) (x : E) : ℝ :=
  (lieDeriv g ((lieDeriv f)^[r - 1] h) x)⁻¹

theorem linearizingBeta_def (f g : E → E) (r : ℕ) (h : E → ℝ) :
    linearizingBeta f g r h = fun x ↦ (lieDeriv g ((lieDeriv f)^[r - 1] h) x)⁻¹ := by rfl

@[simp, grind =]
theorem linearizingBeta_apply (f g : E → E) (r : ℕ) (h : E → ℝ) (x : E) :
    linearizingBeta f g r h x = (lieDeriv g ((lieDeriv f)^[r - 1] h) x)⁻¹ := by rfl

/-- The `r × r` Brunovsky shift matrix `A` with ones on the first superdiagonal and zeros
elsewhere. -/
def brunovskyA (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

theorem brunovskyA_def (r : ℕ) :
    brunovskyA r =
      Matrix.of fun (i j : Fin r) ↦ if (i : ℕ) + 1 = (j : ℕ) then (1 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem brunovskyA_apply (r : ℕ) (i j : Fin r) :
    brunovskyA r i j = if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := by rfl

/-- Action of `brunovskyA r` on a vector `z : Fin r → ℝ` shifts coordinates up by one index and
places `0` in the last coordinate. -/
theorem brunovskyA_mulVec_apply {r : ℕ} (z : Fin r → ℝ) (i : Fin r) :
    (brunovskyA r *ᵥ z) i = if h : (i : ℕ) + 1 < r then z ⟨(i : ℕ) + 1, h⟩ else 0 := by
  simp only [mulVec, dotProduct, brunovskyA_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩]
    · simp
    · intro j _ hjne
      have hval : (i : ℕ) + 1 ≠ (j : ℕ) := fun heq ↦ hjne (Fin.ext heq.symm)
      simp [hval]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hval : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
    simp [hval]

/-- The `r × 1` Brunovsky input matrix `B` with `1` in row `r - 1` and `0` elsewhere. -/
def brunovskyB (r : ℕ) : Matrix (Fin r) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if (i : ℕ) + 1 = r then 1 else 0

theorem brunovskyB_def (r : ℕ) :
    brunovskyB r =
      Matrix.of fun (i : Fin r) (_ : Fin 1) ↦ if (i : ℕ) + 1 = r then (1 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem brunovskyB_apply (r : ℕ) (i : Fin r) (j : Fin 1) :
    brunovskyB r i j = if (i : ℕ) + 1 = r then 1 else 0 := by rfl

/-- Vector form `b : Fin r → ℝ` of the single-column Brunovsky input matrix `brunovskyB r`. -/
def brunovskyBVec (r : ℕ) : Fin r → ℝ :=
  fun i ↦ brunovskyB r i 0

theorem brunovskyBVec_def (r : ℕ) :
    brunovskyBVec r = fun i ↦ brunovskyB r i 0 := by rfl

@[simp, grind =]
theorem brunovskyBVec_apply (r : ℕ) (i : Fin r) :
    brunovskyBVec r i = if (i : ℕ) + 1 = r then 1 else 0 := by rfl

/-- Bridge equating `brunovskyBVec r i` with column `0` of `brunovskyB r`. -/
theorem brunovskyBVec_eq_brunovskyB (r : ℕ) (i : Fin r) :
    brunovskyBVec r i = brunovskyB r i 0 := by rfl

end FeedbackLinearization

/-! ### 4. Data-driven dictionaries, least-squares objectives, and single-step estimators -/

section DataDriven

/-- Inverse control offset `ζ(x) = -α(x) / β(x)` in `v = ζ(x) + η(x) u`. -/
noncomputable def invCtrlZeta {X₀ : Type*} (α β : X₀ → ℝ) (x : X₀) : ℝ :=
  -α x / β x

theorem invCtrlZeta_def {X₀ : Type*} (α β : X₀ → ℝ) :
    invCtrlZeta α β = fun x ↦ -α x / β x := by rfl

@[simp, grind =]
theorem invCtrlZeta_apply {X₀ : Type*} (α β : X₀ → ℝ) (x : X₀) :
    invCtrlZeta α β x = -α x / β x := by rfl

/-- Inverse control gain `η(x) = (β(x))⁻¹` in `v = ζ(x) + η(x) u`. -/
noncomputable def invCtrlEta {X₀ : Type*} (β : X₀ → ℝ) (x : X₀) : ℝ :=
  (β x)⁻¹

theorem invCtrlEta_def {X₀ : Type*} (β : X₀ → ℝ) :
    invCtrlEta β = fun x ↦ (β x)⁻¹ := by rfl

@[simp, grind =]
theorem invCtrlEta_apply {X₀ : Type*} (β : X₀ → ℝ) (x : X₀) :
    invCtrlEta β x = (β x)⁻¹ := by rfl

/-- Recovered feedback offset `α(x) = -ζ(x) / η(x)` from inverse control functions `(ζ, η)`. -/
noncomputable def recCtrlAlpha {X₀ : Type*} (ζ η : X₀ → ℝ) (x : X₀) : ℝ :=
  -ζ x / η x

theorem recCtrlAlpha_def {X₀ : Type*} (ζ η : X₀ → ℝ) :
    recCtrlAlpha ζ η = fun x ↦ -ζ x / η x := by rfl

@[simp, grind =]
theorem recCtrlAlpha_apply {X₀ : Type*} (ζ η : X₀ → ℝ) (x : X₀) :
    recCtrlAlpha ζ η x = -ζ x / η x := by rfl

/-- Recovered feedback gain `β(x) = (η(x))⁻¹` from inverse control gain `η`. -/
noncomputable def recCtrlBeta {X₀ : Type*} (η : X₀ → ℝ) (x : X₀) : ℝ :=
  (η x)⁻¹

theorem recCtrlBeta_def {X₀ : Type*} (η : X₀ → ℝ) :
    recCtrlBeta η = fun x ↦ (η x)⁻¹ := by rfl

@[simp, grind =]
theorem recCtrlBeta_apply {X₀ : Type*} (η : X₀ → ℝ) (x : X₀) :
    recCtrlBeta η x = (η x)⁻¹ := by rfl

/-- Exact round-trip recovery of `α(x)` from `(invCtrlZeta α β, invCtrlEta β)` when `β(x) ≠ 0`. -/
theorem recCtrlAlpha_invCtrl {X₀ : Type*} {α β : X₀ → ℝ} {x : X₀} (hβ : β x ≠ 0) :
    recCtrlAlpha (invCtrlZeta α β) (invCtrlEta β) x = α x := by
  simp [div_eq_mul_inv, hβ]

/-- Exact round-trip recovery of `β(x)` from `invCtrlEta β`. -/
theorem recCtrlBeta_invCtrl {X₀ : Type*} (β : X₀ → ℝ) (x : X₀) :
    recCtrlBeta (invCtrlEta β) x = β x := by
  simp

/-- Columnwise input-scaled dictionary matrix `Γ(Y) ⊗ U` with entries `Γ i t * u t`. -/
def khatriRaoRowScale {k N : ℕ} (Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) :
    Matrix (Fin k) (Fin N) ℝ :=
  Matrix.of fun i t ↦ Γ i t * u t

theorem khatriRaoRowScale_def {k N : ℕ} (Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) :
    khatriRaoRowScale Γ u = Matrix.of fun i t ↦ Γ i t * u t := by rfl

@[simp, grind =]
theorem khatriRaoRowScale_apply {k N : ℕ} (Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ)
    (i : Fin k) (t : Fin N) :
    khatriRaoRowScale Γ u i t = Γ i t * u t := by rfl

/-- Vertically stacked regressor matrix `[Θ(Y); Γ(Y) ⊗ U]` indexed by `Fin k ⊕ Fin k`. -/
def ioflRegressor {k N : ℕ} (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin N) ℝ :=
  Matrix.of fun ij t ↦ Sum.elim (fun i ↦ Θ i t) (fun j ↦ Γ j t * u t) ij

theorem ioflRegressor_def {k N : ℕ} (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) :
    ioflRegressor Θ Γ u =
      Matrix.of fun ij t ↦ Sum.elim (fun i ↦ Θ i t) (fun j ↦ Γ j t * u t) ij := by rfl

theorem ioflRegressor_apply {k N : ℕ} (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ)
    (ij : Fin k ⊕ Fin k) (t : Fin N) :
    ioflRegressor Θ Γ u ij t = Sum.elim (fun i ↦ Θ i t) (fun j ↦ Γ j t * u t) ij := by rfl

@[simp, grind =]
theorem ioflRegressor_inl {k N : ℕ} (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ)
    (i : Fin k) (t : Fin N) :
    ioflRegressor Θ Γ u (Sum.inl i) t = Θ i t := by rfl

@[simp, grind =]
theorem ioflRegressor_inr {k N : ℕ} (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ)
    (j : Fin k) (t : Fin N) :
    ioflRegressor Θ Γ u (Sum.inr j) t = Γ j t * u t := by rfl

/-- Bridge equating the squared Euclidean `L²` norm on `EuclideanSpace ℝ (Fin r)` with the sum
of squared coordinates. -/
theorem euclideanSpace_norm_sq_eq_sum {r : ℕ} (w : Fin r → ℝ) :
    ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin r))‖ ^ 2 = ∑ i : Fin r, (w i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Input-output feedback linearization least-squares objective summing squared Euclidean `L²`
residuals `‖dz_t - A z_t - b (Gᵀ θ_t + Jᵀ γ_t u_t)‖₂²` across `N` samples. -/
noncomputable def ioflCost {r k N : ℕ} (Z dZ : Matrix (Fin r) (Fin N) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (G J : Fin k → ℝ) : ℝ :=
  ∑ t : Fin N,
    ‖(WithLp.toLp 2 fun i ↦
        dZ i t - (brunovskyA r *ᵥ fun j ↦ Z j t) i -
          brunovskyBVec r i * (G ⬝ᵥ (fun j ↦ Θ j t) + (J ⬝ᵥ fun j ↦ Γ j t) * u t) :
        EuclideanSpace ℝ (Fin r))‖ ^ 2

theorem ioflCost_def {r k N : ℕ} (Z dZ : Matrix (Fin r) (Fin N) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (G J : Fin k → ℝ) :
    ioflCost Z dZ Θ Γ u G J =
      ∑ t : Fin N,
        ‖(WithLp.toLp 2 fun i ↦
            dZ i t - (brunovskyA r *ᵥ fun j ↦ Z j t) i -
              brunovskyBVec r i * (G ⬝ᵥ (fun j ↦ Θ j t) + (J ⬝ᵥ fun j ↦ Γ j t) * u t) :
            EuclideanSpace ℝ (Fin r))‖ ^ 2 := by rfl

@[simp, grind =]
theorem ioflCost_apply {r k N : ℕ} (Z dZ : Matrix (Fin r) (Fin N) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (G J : Fin k → ℝ) :
    ioflCost Z dZ Θ Γ u G J =
      ∑ t : Fin N, ∑ i : Fin r,
        (dZ i t - (brunovskyA r *ᵥ fun j ↦ Z j t) i -
          brunovskyBVec r i * (G ⬝ᵥ (fun j ↦ Θ j t) + (J ⬝ᵥ fun j ↦ Γ j t) * u t)) ^ 2 := by
  rw [ioflCost_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact euclideanSpace_norm_sq_eq_sum _

/-- Full-state data-driven feedback linearization objective with forward finite differences of
dictionary matrices `(D(x_{t+1}) - D(x_t)) / τ`. -/
noncomputable def fullStateFiniteDiffCost {r M k N : ℕ}
    (D : Fin (N + 1) → Matrix (Fin r) (Fin M) ℝ) (τ : ℝ) (θ γ : Fin N → Fin k → ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) : ℝ :=
  ∑ t : Fin N,
    ‖(WithLp.toLp 2 fun i ↦
        ((D t.succ *ᵥ K) i - (D t.castSucc *ᵥ K) i) / τ -
          (brunovskyA r *ᵥ (D t.castSucc *ᵥ K)) i -
          brunovskyBVec r i * (G ⬝ᵥ θ t + (J ⬝ᵥ γ t) * u t) :
        EuclideanSpace ℝ (Fin r))‖ ^ 2

theorem fullStateFiniteDiffCost_def {r M k N : ℕ}
    (D : Fin (N + 1) → Matrix (Fin r) (Fin M) ℝ) (τ : ℝ) (θ γ : Fin N → Fin k → ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    fullStateFiniteDiffCost D τ θ γ u K G J =
      ∑ t : Fin N,
        ‖(WithLp.toLp 2 fun i ↦
            ((D t.succ *ᵥ K) i - (D t.castSucc *ᵥ K) i) / τ -
              (brunovskyA r *ᵥ (D t.castSucc *ᵥ K)) i -
              brunovskyBVec r i * (G ⬝ᵥ θ t + (J ⬝ᵥ γ t) * u t) :
            EuclideanSpace ℝ (Fin r))‖ ^ 2 := by rfl

@[simp, grind =]
theorem fullStateFiniteDiffCost_apply {r M k N : ℕ}
    (D : Fin (N + 1) → Matrix (Fin r) (Fin M) ℝ) (τ : ℝ) (θ γ : Fin N → Fin k → ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    fullStateFiniteDiffCost D τ θ γ u K G J =
      ∑ t : Fin N, ∑ i : Fin r,
        (((D t.succ *ᵥ K) i - (D t.castSucc *ᵥ K) i) / τ -
          (brunovskyA r *ᵥ (D t.castSucc *ᵥ K)) i -
          brunovskyBVec r i * (G ⬝ᵥ θ t + (J ⬝ᵥ γ t) * u t)) ^ 2 := by
  rw [fullStateFiniteDiffCost_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact euclideanSpace_norm_sq_eq_sum _

/-- Full-state data-driven feedback linearization objective for general dictionary matrices `D`
and time-derivative dictionary matrices `dD`. -/
noncomputable def fullStateDerivCost {r M k N : ℕ}
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) : ℝ :=
  ∑ t : Fin N,
    ‖(WithLp.toLp 2 fun i ↦
        (dD t *ᵥ K) i - (brunovskyA r *ᵥ (D t *ᵥ K)) i -
          brunovskyBVec r i * (G ⬝ᵥ (fun j ↦ Θ j t) + (J ⬝ᵥ fun j ↦ Γ j t) * u t) :
        EuclideanSpace ℝ (Fin r))‖ ^ 2

theorem fullStateDerivCost_def {r M k N : ℕ}
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    fullStateDerivCost D dD Θ Γ u K G J =
      ∑ t : Fin N,
        ‖(WithLp.toLp 2 fun i ↦
            (dD t *ᵥ K) i - (brunovskyA r *ᵥ (D t *ᵥ K)) i -
              brunovskyBVec r i * (G ⬝ᵥ (fun j ↦ Θ j t) + (J ⬝ᵥ fun j ↦ Γ j t) * u t) :
            EuclideanSpace ℝ (Fin r))‖ ^ 2 := by rfl

@[simp, grind =]
theorem fullStateDerivCost_apply {r M k N : ℕ}
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    fullStateDerivCost D dD Θ Γ u K G J =
      ∑ t : Fin N, ∑ i : Fin r,
        ((dD t *ᵥ K) i - (brunovskyA r *ᵥ (D t *ᵥ K)) i -
          brunovskyBVec r i * (G ⬝ᵥ (fun j ↦ Θ j t) + (J ⬝ᵥ fun j ↦ Γ j t) * u t)) ^ 2 := by
  rw [fullStateDerivCost_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact euclideanSpace_norm_sq_eq_sum _

/-- For fixed `K`, `fullStateDerivCost` coincides with `ioflCost` on the lifted state matrices
`Z_{i,t} = (D_t K)_i` and `dZ_{i,t} = (dD_t K)_i`. -/
theorem fullStateDerivCost_eq_ioflCost {r M k N : ℕ}
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    fullStateDerivCost D dD Θ Γ u K G J =
      ioflCost (Matrix.of fun i t ↦ (D t *ᵥ K) i) (Matrix.of fun i t ↦ (dD t *ᵥ K) i)
        Θ Γ u G J := by rfl

/-- Finite-difference objective `fullStateFiniteDiffCost` is the specialization of
`fullStateDerivCost` to `dD_t = τ⁻¹ • (D_{t+1} - D_t)`. -/
theorem fullStateFiniteDiffCost_eq_fullStateDerivCost {r M k N : ℕ}
    (D : Fin (N + 1) → Matrix (Fin r) (Fin M) ℝ) (τ : ℝ) (θ γ : Fin N → Fin k → ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    fullStateFiniteDiffCost D τ θ γ u K G J =
      fullStateDerivCost (fun t ↦ D t.castSucc) (fun t ↦ τ⁻¹ • (D t.succ - D t.castSucc))
        (Matrix.of fun j t ↦ θ t j) (Matrix.of fun j t ↦ γ t j) u K G J := by
  rw [fullStateFiniteDiffCost_apply, fullStateDerivCost_apply]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hd : ((τ⁻¹ • (D t.succ - D t.castSucc)) *ᵥ K) i =
      ((D t.succ *ᵥ K) i - (D t.castSucc *ᵥ K) i) / τ := by
    rw [smul_mulVec, sub_mulVec]
    simp [div_eq_inv_mul]
  rw [hd]
  rfl

/-- Single-step Moore–Penrose least-squares estimator
`[Gᵀ Jᵀ] = Bᵀ (dZ - A Z) [Θ(Y); Γ(Y) ⊗ U]⁺` for input-output feedback linearization. -/
noncomputable def singleStepIOFL {r k N : ℕ} (Z dZ : Matrix (Fin r) (Fin N) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) :
    Matrix (Fin 1) (Fin k ⊕ Fin k) ℝ :=
  (brunovskyB r)ᵀ * (dZ - brunovskyA r * Z) * (ioflRegressor Θ Γ u).pinv

theorem singleStepIOFL_def {r k N : ℕ} (Z dZ : Matrix (Fin r) (Fin N) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) :
    singleStepIOFL Z dZ Θ Γ u =
      (brunovskyB r)ᵀ * (dZ - brunovskyA r * Z) * (ioflRegressor Θ Γ u).pinv := by rfl

@[simp, grind =]
theorem singleStepIOFL_apply {r k N : ℕ} (Z dZ : Matrix (Fin r) (Fin N) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ)
    (i : Fin 1) (ij : Fin k ⊕ Fin k) :
    singleStepIOFL Z dZ Θ Γ u i ij =
      ((brunovskyB r)ᵀ * (dZ - brunovskyA r * Z) * (ioflRegressor Θ Γ u).pinv) i ij := by rfl

/-- Single-step Moore–Penrose least-squares estimator for full-state feedback linearization with
state-dictionary parameter `K : Fin M → ℝ`. -/
noncomputable def singleStepFullState {r M k N : ℕ}
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (K : Fin M → ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) :
    Matrix (Fin 1) (Fin k ⊕ Fin k) ℝ :=
  singleStepIOFL (Matrix.of fun i t ↦ (D t *ᵥ K) i) (Matrix.of fun i t ↦ (dD t *ᵥ K) i) Θ Γ u

theorem singleStepFullState_def {r M k N : ℕ}
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (K : Fin M → ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) :
    singleStepFullState D dD K Θ Γ u =
      singleStepIOFL (Matrix.of fun i t ↦ (D t *ᵥ K) i)
        (Matrix.of fun i t ↦ (dD t *ᵥ K) i) Θ Γ u := by rfl

@[simp, grind =]
theorem singleStepFullState_apply {r M k N : ℕ}
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (K : Fin M → ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ)
    (i : Fin 1) (ij : Fin k ⊕ Fin k) :
    singleStepFullState D dD K Θ Γ u i ij =
      ((brunovskyB r)ᵀ *
        (Matrix.of (fun l t ↦ (dD t *ᵥ K) l) -
          brunovskyA r * Matrix.of (fun l t ↦ (D t *ᵥ K) l)) *
        (ioflRegressor Θ Γ u).pinv) i ij := by rfl

end DataDriven

end Papers.arxiv_2210_05046
