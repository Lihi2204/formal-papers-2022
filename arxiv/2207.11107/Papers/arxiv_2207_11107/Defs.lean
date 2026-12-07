module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buris Tongnoi, "Tseng's Algorithm with
   Extrapolation from the Past Endowed with Variable Metrics and Error Terms",
   arXiv:2207.11107 (v1), https://arxiv.org/abs/2207.11107. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.VariableMetricFejer
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Problem Formulations and Variable-Metric Monotone Operator Preliminaries

Formalization of the composite primal-dual monotone inclusion problem, the Fenchel–Rockafellar
primal-dual convex minimization problem, the separation between cocoercive and monotone
Lipschitzian operators, and the Hilbert-space variable-metric and monotone-operator preliminaries
of Buris Tongnoi, *Tseng's Algorithm with Extrapolation from the Past Endowed with Variable
Metrics and Error Terms* (`arXiv:2207.11107v1`), Sections 1 and 2, proved under standard Lean
axioms.

## Main declarations

- Composite primal-dual monotone inclusions: `compositeInclusionOp`, `IsPrimalInclusionSol`,
  `IsDualInclusionSol`, `IsExistentialDualInclusionSol`, `IsDualInclusionSol.toExistential`,
  `exists_isPrimalInclusionSol_of_isDualInclusionSol`.
- Primal-dual convex minimization objectives and solution predicates: `primalConvexObj`,
  `primalConvexObjUnshifted`, `primalConvexObj_zero`, `dualConvexObj`, `dualConvexObjUnshifted`,
  `dualConvexObj_zero`, `IsPrimalConvexSol`, `IsPrimalConvexSolUnshifted`, `IsDualConvexSol`,
  `IsDualConvexSolUnshifted`.
- Cocoercivity versus monotone Lipschitzianity:
  `isMonotoneOperator_and_lipschitzWith_of_isCocoercive`,
  `exists_monotone_lipschitz_not_isCocoercive`.
- Convex analysis and variable-metric operator preliminaries: `directSumMap`,
  `subdifferential_opInv_eq_fenchelConjugate`, `fenchelConjugate_charIndicator_eq_supportFun`,
  `infConv_charIndicator_norm_eq_infDist`, `eq_metricProx_iff_isMinOn_of_inPosSelfAdjointCone`,
  `metricProx_eq_resolvent_subdifferential`, `metricProjector_eq_metricProx_charIndicator`,
  `metricProx_id_eq_proximalOp_one`.
- Variable-metric quasi-Fejér and monotone-operator background results:
  `isVarMetricQuasiFejer_iff_summable`, `loewner_inv_properties`,
  `preconditioned_resolvent_properties`, `tendsto_of_le_one_add_mul_add`,
  `quasiFejer_tendsto_and_isBounded`, `scalar_recurrence_properties`,
  `maximalMonotone_graph_closed`, `exists_posCone_pointwise_limit`,
  `quasiFejer_weak_convergence_iff`.

## Source correspondence

Anchored to `arXiv_Upload_var_metric_Tseng.tex` (lines 78–298):
- Section 1, Problem 1: `compositeInclusionOp`, `IsPrimalInclusionSol`,
  `IsDualInclusionSol`, `IsExistentialDualInclusionSol`.
- Section 1, Problem 2: `primalConvexObj`,
  `primalConvexObjUnshifted`, `dualConvexObj`, `dualConvexObjUnshifted`, `IsPrimalConvexSol`,
  `IsPrimalConvexSolUnshifted`, `IsDualConvexSol`, `IsDualConvexSolUnshifted`.
- Section 1, cocoercive vs. monotone Lipschitzian remark (line 132):
  `isMonotoneOperator_and_lipschitzWith_of_isCocoercive`,
  `exists_monotone_lipschitz_not_isCocoercive`.
- Section 2, Preliminaries: `directSumMap`, `subdifferential_opInv_eq_fenchelConjugate`,
  `fenchelConjugate_charIndicator_eq_supportFun`, `infConv_charIndicator_norm_eq_infDist`,
  `eq_metricProx_iff_isMinOn_of_inPosSelfAdjointCone`,
  `metricProx_eq_resolvent_subdifferential`, `metricProjector_eq_metricProx_charIndicator`,
  `metricProx_id_eq_proximalOp_one`.
- Section 2, Definition 1:
  `MonotoneOperator.IsVarMetricQuasiFejer`, `isVarMetricQuasiFejer_iff_summable`.
- Section 2, Lemma 2: `loewner_inv_properties`.
- Section 2, Lemma 3: `preconditioned_resolvent_properties`.
- Section 2, Lemma 4: `tendsto_of_le_one_add_mul_add`.
- Section 2, Proposition 5: `quasiFejer_tendsto_and_isBounded`.
- Section 2, Lemma 6: `scalar_recurrence_properties`.
- Section 2, Proposition 7: `maximalMonotone_graph_closed`.
- Section 2, Lemma 8: `exists_posCone_pointwise_limit`.
- Section 2, Theorem 9: `quasiFejer_weak_convergence_iff`.
-/

public section

namespace Papers.arxiv_2207_11107

open Bornology ContinuousLinearMap Filter MonotoneOperator Set Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

/-! ### Composite Monotone Primal-Dual Inclusion Problem -/

section CompositeMonotoneInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)] [∀ i, CompleteSpace (G i)]

/-- The composite set-valued operator
$x \mapsto A x + \sum_i L_i^*(B_i(L_i x - r_i)) + C x$ on a real Hilbert space $H$. -/
def compositeInclusionOp (A : H → Set H) (B : ∀ i, G i → Set (G i))
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (C : H → H) (x : H) : Set H :=
  {z : H | ∃ u ∈ A x, ∃ w : ∀ i, G i,
    (∀ i, w i ∈ B i (L i x - r i)) ∧ z = u + (∑ i, (L i).adjoint (w i)) + C x}
/-- Definitional unfolding of `compositeInclusionOp`. -/
theorem compositeInclusionOp_def (A : H → Set H) (B : ∀ i, G i → Set (G i))
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (C : H → H) (x : H) :
    compositeInclusionOp A B L r C x =
      {z : H | ∃ u ∈ A x, ∃ w : ∀ i, G i,
        (∀ i, w i ∈ B i (L i x - r i)) ∧ z = u + (∑ i, (L i).adjoint (w i)) + C x} := by rfl
/-- Membership characterization for `compositeInclusionOp`. -/
@[simp, grind =] theorem mem_compositeInclusionOp_iff {A : H → Set H} {B : ∀ i, G i → Set (G i)}
    {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {C : H → H} {x z : H} :
    z ∈ compositeInclusionOp A B L r C x ↔
      ∃ u ∈ A x, ∃ w : ∀ i, G i,
        (∀ i, w i ∈ B i (L i x - r i)) ∧ z = u + (∑ i, (L i).adjoint (w i)) + C x := by rfl

/-- Primal composite monotone inclusion solution predicate:
$\bar{x} \in H$ satisfies $z \in A\bar{x} + \sum_i L_i^*(B_i(L_i\bar{x} - r_i)) + C\bar{x}$. -/
def IsPrimalInclusionSol (z : H) (A : H → Set H) (B : ∀ i, G i → Set (G i))
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (C : H → H) (x_bar : H) : Prop :=
  z ∈ compositeInclusionOp A B L r C x_bar
/-- Definitional unfolding of `IsPrimalInclusionSol`. -/
theorem isPrimalInclusionSol_def (z : H) (A : H → Set H) (B : ∀ i, G i → Set (G i))
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (C : H → H) (x_bar : H) :
    IsPrimalInclusionSol z A B L r C x_bar = (z ∈ compositeInclusionOp A B L r C x_bar) := by rfl
/-- Explicit witness characterization of `IsPrimalInclusionSol`. -/
@[simp, grind =] theorem isPrimalInclusionSol_iff {z : H} {A : H → Set H}
    {B : ∀ i, G i → Set (G i)} {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {C : H → H} {x_bar : H} :
    IsPrimalInclusionSol z A B L r C x_bar ↔
      ∃ u ∈ A x_bar, ∃ w : ∀ i, G i,
        (∀ i, w i ∈ B i (L i x_bar - r i)) ∧
          z = u + (∑ i, (L i).adjoint (w i)) + C x_bar := by rfl

/-- Range qualification $z \in \mathrm{ran}(A + \sum_i L_i^*(B_i(L_i \cdot - r_i)) + C)$ holds if
and only if a primal inclusion solution exists. -/
theorem mem_operatorRange_compositeInclusionOp_iff {z : H} {A : H → Set H}
    {B : ∀ i, G i → Set (G i)} {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {C : H → H} :
    z ∈ operatorRange (compositeInclusionOp A B L r C) ↔
      ∃ x_bar : H, IsPrimalInclusionSol z A B L r C x_bar := by simp [mem_operatorRange_iff]

/-- Universal dual composite monotone inclusion solution predicate: $\bar{v} \in \bigoplus_i G_i$
admits $x \in H$ with $z - \sum_i L_i^* \bar{v}_i \in (A + C)(x)$ and
$\bar{v}_i \in B_i(L_i x - r_i)$ for all $i$. -/
def IsDualInclusionSol (z : H) (A : H → Set H) (B : ∀ i, G i → Set (G i))
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (C : H → H) (v_bar : PiLp 2 G) : Prop :=
  ∃ x : H, z - (∑ i, (L i).adjoint (v_bar i)) ∈ opAdd A (ofFun C) x ∧
    ∀ i, v_bar i ∈ B i (L i x - r i)
/-- Definitional unfolding of `IsDualInclusionSol`. -/
theorem isDualInclusionSol_def (z : H) (A : H → Set H) (B : ∀ i, G i → Set (G i))
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (C : H → H) (v_bar : PiLp 2 G) :
    IsDualInclusionSol z A B L r C v_bar =
      (∃ x : H, z - (∑ i, (L i).adjoint (v_bar i)) ∈ opAdd A (ofFun C) x ∧
        ∀ i, v_bar i ∈ B i (L i x - r i)) := by rfl
/-- Characterization of `IsDualInclusionSol` via explicit element membership in $A x$. -/
@[simp, grind =] theorem isDualInclusionSol_iff {z : H} {A : H → Set H} {B : ∀ i, G i → Set (G i)}
    {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {C : H → H} {v_bar : PiLp 2 G} :
    IsDualInclusionSol z A B L r C v_bar ↔
      ∃ x : H, (∃ u ∈ A x, u + C x = z - ∑ i, (L i).adjoint (v_bar i)) ∧
        ∀ i, v_bar i ∈ B i (L i x - r i) := by simp [IsDualInclusionSol]

/-- Existential-index dual composite inclusion predicate matching the literal display with
$\exists i,\, \bar{v}_i \in B_i(L_i x - r_i)$. -/
def IsExistentialDualInclusionSol (z : H) (A : H → Set H) (B : ∀ i, G i → Set (G i))
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (C : H → H) (v_bar : PiLp 2 G) : Prop :=
  ∃ x : H, z - (∑ i, (L i).adjoint (v_bar i)) ∈ opAdd A (ofFun C) x ∧
    ∃ i, v_bar i ∈ B i (L i x - r i)
/-- Definitional unfolding of `IsExistentialDualInclusionSol`. -/
theorem isExistentialDualInclusionSol_def (z : H) (A : H → Set H) (B : ∀ i, G i → Set (G i))
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (C : H → H) (v_bar : PiLp 2 G) :
    IsExistentialDualInclusionSol z A B L r C v_bar =
      (∃ x : H, z - (∑ i, (L i).adjoint (v_bar i)) ∈ opAdd A (ofFun C) x ∧
        ∃ i, v_bar i ∈ B i (L i x - r i)) := by rfl
/-- Characterization of `IsExistentialDualInclusionSol` via explicit element membership in $A x$. -/
@[simp, grind =] theorem isExistentialDualInclusionSol_iff {z : H} {A : H → Set H}
    {B : ∀ i, G i → Set (G i)} {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {C : H → H}
    {v_bar : PiLp 2 G} :
    IsExistentialDualInclusionSol z A B L r C v_bar ↔
      ∃ x : H, (∃ u ∈ A x, u + C x = z - ∑ i, (L i).adjoint (v_bar i)) ∧
        ∃ i, v_bar i ∈ B i (L i x - r i) := by simp [IsExistentialDualInclusionSol]

/-- Over a nonempty index type, every universal dual inclusion solution satisfies the existential
dual inclusion condition. -/
theorem IsDualInclusionSol.toExistential [Nonempty ι] {z : H} {A : H → Set H}
    {B : ∀ i, G i → Set (G i)} {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {C : H → H}
    {v_bar : PiLp 2 G} (hv : IsDualInclusionSol z A B L r C v_bar) :
    IsExistentialDualInclusionSol z A B L r C v_bar := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨x, hx, hall⟩ := hv
  exact ⟨x, hx, ⟨i₀, hall i₀⟩⟩

/-- Any witness $x \in H$ to `IsDualInclusionSol` is a primal inclusion solution. -/
theorem exists_isPrimalInclusionSol_of_isDualInclusionSol {z : H} {A : H → Set H}
    {B : ∀ i, G i → Set (G i)} {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {C : H → H}
    {v_bar : PiLp 2 G} (hv : IsDualInclusionSol z A B L r C v_bar) :
    ∃ x_bar : H, IsPrimalInclusionSol z A B L r C x_bar := by
  obtain ⟨x, ⟨u, hu, heq⟩, hall⟩ := isDualInclusionSol_iff.mp hv
  refine ⟨x, isPrimalInclusionSol_iff.mpr ⟨u, hu, fun i ↦ v_bar i, hall, ?_⟩⟩
  calc z = (z - ∑ i, (L i).adjoint (v_bar i)) + ∑ i, (L i).adjoint (v_bar i) :=
        (sub_add_cancel _ _).symm
    _ = (u + C x) + ∑ i, (L i).adjoint (v_bar i) := by rw [heq]
    _ = u + (∑ i, (L i).adjoint (v_bar i)) + C x := by abel

end CompositeMonotoneInclusion

/-! ### Primal-Dual Convex Minimization Problem -/

section PrimalConvexMinimization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)]

/-- Shifted composite primal convex objective
$x \mapsto f(x) + \sum_i g_i(L_i x - r_i) + (h(x) - \langle x, z \rangle)$. -/
noncomputable def primalConvexObj (z : H) (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (h : H → ℝ) (x : H) : EReal :=
  f x + (∑ i, g i (L i x - r i)) + ((h x - ⟪x, z⟫_ℝ : ℝ) : EReal)
/-- Definitional unfolding of `primalConvexObj`. -/
theorem primalConvexObj_def (z : H) (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (h : H → ℝ) :
    primalConvexObj z f g L r h =
      fun x ↦ f x + (∑ i, g i (L i x - r i)) + ((h x - ⟪x, z⟫_ℝ : ℝ) : EReal) := by rfl
/-- Pointwise evaluation of `primalConvexObj`. -/
@[simp, grind =] theorem primalConvexObj_apply (z : H) (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (h : H → ℝ) (x : H) :
    primalConvexObj z f g L r h x =
      f x + (∑ i, g i (L i x - r i)) + ((h x : EReal) - (⟪x, z⟫_ℝ : EReal)) := by
  rw [primalConvexObj, EReal.coe_sub]

/-- Unshifted composite primal convex objective $x \mapsto f(x) + \sum_i g_i(L_i x) + h(x)$. -/
noncomputable def primalConvexObjUnshifted (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (h : H → ℝ) (x : H) : EReal :=
  f x + (∑ i, g i (L i x)) + (h x : EReal)
/-- Definitional unfolding of `primalConvexObjUnshifted`. -/
theorem primalConvexObjUnshifted_def (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (h : H → ℝ) :
    primalConvexObjUnshifted f g L h = fun x ↦ f x + (∑ i, g i (L i x)) + (h x : EReal) := by rfl
/-- Pointwise evaluation of `primalConvexObjUnshifted`. -/
@[simp, grind =] theorem primalConvexObjUnshifted_apply (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (h : H → ℝ) (x : H) :
    primalConvexObjUnshifted f g L h x = f x + (∑ i, g i (L i x)) + (h x : EReal) := by rfl

/-- At $z = 0$ and $r = 0$, `primalConvexObj` coincides with `primalConvexObjUnshifted`. -/
@[simp] theorem primalConvexObj_zero (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (h : H → ℝ) :
    primalConvexObj 0 f g L 0 h = primalConvexObjUnshifted f g L h := by ext x; simp
/-- Pointwise specialization of `primalConvexObj` at $z = 0$ and $r = 0$. -/
theorem primalConvexObj_zero_apply (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (h : H → ℝ) (x : H) :
    primalConvexObj 0 f g L 0 h x = primalConvexObjUnshifted f g L h x :=
  congrFun (primalConvexObj_zero f g L h) x

/-- Optimality predicate for the shifted composite primal convex problem. -/
def IsPrimalConvexSol (z : H) (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (h : H → ℝ) (x_bar : H) : Prop :=
  IsMinOn (primalConvexObj z f g L r h) Set.univ x_bar ∧
    primalConvexObj z f g L r h x_bar ≠ ⊤
/-- Definitional unfolding of `IsPrimalConvexSol`. -/
theorem isPrimalConvexSol_def (z : H) (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (h : H → ℝ) (x_bar : H) :
    IsPrimalConvexSol z f g L r h x_bar =
      (IsMinOn (primalConvexObj z f g L r h) Set.univ x_bar ∧
        primalConvexObj z f g L r h x_bar ≠ ⊤) := by rfl
/-- Unfolding equivalence for `IsPrimalConvexSol`. -/
@[grind =] theorem isPrimalConvexSol_iff {z : H} {f : H → EReal} {g : ∀ i, G i → EReal}
    {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {h : H → ℝ} {x_bar : H} :
    IsPrimalConvexSol z f g L r h x_bar ↔
      IsMinOn (primalConvexObj z f g L r h) Set.univ x_bar ∧
        primalConvexObj z f g L r h x_bar ≠ ⊤ := by rfl

/-- Optimality predicate for the unshifted composite primal convex problem. -/
def IsPrimalConvexSolUnshifted (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (h : H → ℝ) (x_bar : H) : Prop :=
  IsMinOn (primalConvexObjUnshifted f g L h) Set.univ x_bar ∧
    primalConvexObjUnshifted f g L h x_bar ≠ ⊤
/-- Definitional unfolding of `IsPrimalConvexSolUnshifted`. -/
theorem isPrimalConvexSolUnshifted_def (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (h : H → ℝ) (x_bar : H) :
    IsPrimalConvexSolUnshifted f g L h x_bar =
      (IsMinOn (primalConvexObjUnshifted f g L h) Set.univ x_bar ∧
        primalConvexObjUnshifted f g L h x_bar ≠ ⊤) := by rfl
/-- Unfolding equivalence for `IsPrimalConvexSolUnshifted`. -/
@[grind =] theorem isPrimalConvexSolUnshifted_iff {f : H → EReal} {g : ∀ i, G i → EReal}
    {L : ∀ i, H →L[ℝ] G i} {h : H → ℝ} {x_bar : H} :
    IsPrimalConvexSolUnshifted f g L h x_bar ↔
      IsMinOn (primalConvexObjUnshifted f g L h) Set.univ x_bar ∧
        primalConvexObjUnshifted f g L h x_bar ≠ ⊤ := by rfl

/-- At $z = 0$ and $r = 0$, `IsPrimalConvexSol` coincides with `IsPrimalConvexSolUnshifted`. -/
@[simp] theorem isPrimalConvexSol_zero_iff {f : H → EReal} {g : ∀ i, G i → EReal}
    {L : ∀ i, H →L[ℝ] G i} {h : H → ℝ} {x_bar : H} :
    IsPrimalConvexSol 0 f g L 0 h x_bar ↔ IsPrimalConvexSolUnshifted f g L h x_bar := by
  rw [IsPrimalConvexSol, IsPrimalConvexSolUnshifted, primalConvexObj_zero]

end PrimalConvexMinimization

section DualConvexMinimization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)] [∀ i, CompleteSpace (G i)]

/-- Shifted Fenchel–Rockafellar dual convex objective
$v \mapsto (f^* \mathbin{\square} h^*)(z - \sum_i L_i^* v_i) +
\sum_i (g_i^*(v_i) + \langle v_i, r_i \rangle)$. -/
noncomputable def dualConvexObj (z : H) (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (h : H → ℝ) (v : PiLp 2 G) : EReal :=
  infConv (TauCeti.fenchelConjugate (innerₗ H) f)
    (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (h x : EReal)))
    (z - ∑ i, (L i).adjoint (v i)) +
    ∑ i, (TauCeti.fenchelConjugate (innerₗ (G i)) (g i) (v i) + ((⟪v i, r i⟫_ℝ : ℝ) : EReal))
/-- Definitional unfolding of `dualConvexObj`. -/
theorem dualConvexObj_def (z : H) (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (h : H → ℝ) :
    dualConvexObj z f g L r h = fun v ↦
      infConv (TauCeti.fenchelConjugate (innerₗ H) f)
        (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (h x : EReal)))
        (z - ∑ i, (L i).adjoint (v i)) +
        ∑ i, (TauCeti.fenchelConjugate (innerₗ (G i)) (g i) (v i) +
          ((⟪v i, r i⟫_ℝ : ℝ) : EReal)) := by rfl
/-- Pointwise evaluation of `dualConvexObj`. -/
@[simp, grind =] theorem dualConvexObj_apply (z : H) (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (h : H → ℝ) (v : PiLp 2 G) :
    dualConvexObj z f g L r h v =
      infConv (TauCeti.fenchelConjugate (innerₗ H) f)
        (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (h x : EReal)))
        (z - ∑ i, (L i).adjoint (v i)) +
        ∑ i, (TauCeti.fenchelConjugate (innerₗ (G i)) (g i) (v i) +
          ((⟪v i, r i⟫_ℝ : ℝ) : EReal)) := by rfl

/-- Unshifted Fenchel–Rockafellar dual convex objective
$v \mapsto (f^* \mathbin{\square} h^*)(-\sum_i L_i^* v_i) + \sum_i g_i^*(v_i)$. -/
noncomputable def dualConvexObjUnshifted (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (h : H → ℝ) (v : PiLp 2 G) : EReal :=
  infConv (TauCeti.fenchelConjugate (innerₗ H) f)
    (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (h x : EReal)))
    (-∑ i, (L i).adjoint (v i)) +
    ∑ i, TauCeti.fenchelConjugate (innerₗ (G i)) (g i) (v i)
/-- Definitional unfolding of `dualConvexObjUnshifted`. -/
theorem dualConvexObjUnshifted_def (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (h : H → ℝ) :
    dualConvexObjUnshifted f g L h = fun v ↦
      infConv (TauCeti.fenchelConjugate (innerₗ H) f)
        (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (h x : EReal)))
        (-∑ i, (L i).adjoint (v i)) +
        ∑ i, TauCeti.fenchelConjugate (innerₗ (G i)) (g i) (v i) := by rfl
/-- Pointwise evaluation of `dualConvexObjUnshifted`. -/
@[simp, grind =] theorem dualConvexObjUnshifted_apply (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (h : H → ℝ) (v : PiLp 2 G) :
    dualConvexObjUnshifted f g L h v =
      infConv (TauCeti.fenchelConjugate (innerₗ H) f)
        (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (h x : EReal)))
        (-∑ i, (L i).adjoint (v i)) +
        ∑ i, TauCeti.fenchelConjugate (innerₗ (G i)) (g i) (v i) := by rfl

/-- At $z = 0$ and $r = 0$, `dualConvexObj` coincides with `dualConvexObjUnshifted`. -/
@[simp] theorem dualConvexObj_zero (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (h : H → ℝ) :
    dualConvexObj 0 f g L 0 h = dualConvexObjUnshifted f g L h := by ext v; simp
/-- Pointwise specialization of `dualConvexObj` at $z = 0$ and $r = 0$. -/
theorem dualConvexObj_zero_apply (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (h : H → ℝ) (v : PiLp 2 G) :
    dualConvexObj 0 f g L 0 h v = dualConvexObjUnshifted f g L h v :=
  congrFun (dualConvexObj_zero f g L h) v

/-- Optimality predicate for the shifted Fenchel–Rockafellar dual convex problem. -/
def IsDualConvexSol (z : H) (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (h : H → ℝ) (v_bar : PiLp 2 G) : Prop :=
  IsMinOn (dualConvexObj z f g L r h) Set.univ v_bar ∧
    dualConvexObj z f g L r h v_bar ≠ ⊤
/-- Definitional unfolding of `IsDualConvexSol`. -/
theorem isDualConvexSol_def (z : H) (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (h : H → ℝ) (v_bar : PiLp 2 G) :
    IsDualConvexSol z f g L r h v_bar =
      (IsMinOn (dualConvexObj z f g L r h) Set.univ v_bar ∧
        dualConvexObj z f g L r h v_bar ≠ ⊤) := by rfl
/-- Unfolding equivalence for `IsDualConvexSol`. -/
@[grind =] theorem isDualConvexSol_iff {z : H} {f : H → EReal} {g : ∀ i, G i → EReal}
    {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {h : H → ℝ} {v_bar : PiLp 2 G} :
    IsDualConvexSol z f g L r h v_bar ↔
      IsMinOn (dualConvexObj z f g L r h) Set.univ v_bar ∧
        dualConvexObj z f g L r h v_bar ≠ ⊤ := by rfl

/-- Optimality predicate for the unshifted Fenchel–Rockafellar dual convex problem. -/
def IsDualConvexSolUnshifted (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (h : H → ℝ) (v_bar : PiLp 2 G) : Prop :=
  IsMinOn (dualConvexObjUnshifted f g L h) Set.univ v_bar ∧
    dualConvexObjUnshifted f g L h v_bar ≠ ⊤
/-- Definitional unfolding of `IsDualConvexSolUnshifted`. -/
theorem isDualConvexSolUnshifted_def (f : H → EReal) (g : ∀ i, G i → EReal)
    (L : ∀ i, H →L[ℝ] G i) (h : H → ℝ) (v_bar : PiLp 2 G) :
    IsDualConvexSolUnshifted f g L h v_bar =
      (IsMinOn (dualConvexObjUnshifted f g L h) Set.univ v_bar ∧
        dualConvexObjUnshifted f g L h v_bar ≠ ⊤) := by rfl
/-- Unfolding equivalence for `IsDualConvexSolUnshifted`. -/
@[grind =] theorem isDualConvexSolUnshifted_iff {f : H → EReal} {g : ∀ i, G i → EReal}
    {L : ∀ i, H →L[ℝ] G i} {h : H → ℝ} {v_bar : PiLp 2 G} :
    IsDualConvexSolUnshifted f g L h v_bar ↔
      IsMinOn (dualConvexObjUnshifted f g L h) Set.univ v_bar ∧
        dualConvexObjUnshifted f g L h v_bar ≠ ⊤ := by rfl

/-- At $z = 0$ and $r = 0$, `IsDualConvexSol` coincides with `IsDualConvexSolUnshifted`. -/
@[simp] theorem isDualConvexSol_zero_iff {f : H → EReal} {g : ∀ i, G i → EReal}
    {L : ∀ i, H →L[ℝ] G i} {h : H → ℝ} {v_bar : PiLp 2 G} :
    IsDualConvexSol 0 f g L 0 h v_bar ↔ IsDualConvexSolUnshifted f g L h v_bar := by
  rw [IsDualConvexSol, IsDualConvexSolUnshifted, dualConvexObj_zero]

end DualConvexMinimization

/-! ### Cocoercivity Versus Monotone Lipschitzianity -/

section CocoerciveVsMonotoneLipschitz

/-- Every $\beta$-cocoercive operator ($\beta > 0$) on a real inner product space is monotone and
$\beta^{-1}$-Lipschitzian. -/
theorem isMonotoneOperator_and_lipschitzWith_of_isCocoercive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {β : ℝ} (hβ : 0 < β) {T : H → H}
    (hT : IsCocoercive β T) :
    IsMonotoneOperator T ∧ (∀ x y : H, ‖T x - T y‖ ≤ β⁻¹ * ‖x - y‖) ∧
      LipschitzWith (Real.toNNReal β⁻¹) T :=
  ⟨hT.isMonotoneOperator hβ.le, hT.norm_sub_le hβ, hT.lipschitzWith hβ⟩

/-- Planar skew-symmetric rotation witness: there exists a continuous linear operator on
$\mathbb{R}^2$ that is monotone and $1$-Lipschitzian yet not $\beta$-cocoercive for any
$\beta > 0$. -/
theorem exists_monotone_lipschitz_not_isCocoercive :
    ∃ T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsMonotoneOperator T ∧ LipschitzWith 1 T ∧ ∀ β > 0, ¬ IsCocoercive β T := by
  let rotLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![-x.ofLp 1, x.ofLp 0]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, add_comm]
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] }
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖rotLin x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖rotLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [rotLin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    rotLin.mkContinuous 1 fun x ↦ by rw [one_mul, hnorm x]
  have hskew : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪T z, z⟫_ℝ = 0 := fun z ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [T, LinearMap.mkContinuous_apply, rotLin, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      conj_trivial]
    ring
  refine ⟨T, fun x y ↦ ?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun β hβ hcoc ↦ ?_⟩
  · rw [← map_sub, hskew (x - y)]
  · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (hnorm (x - y)).le
  · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hTe₀ : ‖T e₀ - T 0‖ ^ 2 = 1 := by
      rw [map_zero, sub_zero]; change ‖rotLin e₀‖ ^ 2 = 1; rw [hnorm e₀, he₀_norm]
    have hineq := hcoc e₀ 0
    rw [hTe₀, mul_one, map_zero, sub_zero, sub_zero, hskew e₀] at hineq
    linarith

end CocoerciveVsMonotoneLipschitz

/-! ### Convex Analysis, Variable-Metric Proximity, and Operator Preliminaries -/

section Preliminaries

/-- Direct-sum summation map $\bigoplus_{i} T_i : (y_i)_i \mapsto \sum_i T_i(y_i)$ on the
Hilbert direct sum `PiLp 2 G`. -/
def directSumMap {ι : Type*} [Fintype ι] {G : ι → Type*} {R : Type*} [AddCommMonoid R]
    (T : ∀ i, G i → R) (y : PiLp 2 G) : R := ∑ i, T i (y i)
/-- Definitional unfolding of `directSumMap`. -/
theorem directSumMap_def {ι : Type*} [Fintype ι] {G : ι → Type*} {R : Type*} [AddCommMonoid R]
    (T : ∀ i, G i → R) : directSumMap T = fun y : PiLp 2 G ↦ ∑ i, T i (y i) := by rfl
/-- Pointwise evaluation of `directSumMap`. -/
@[simp, grind =] theorem directSumMap_apply {ι : Type*} [Fintype ι] {G : ι → Type*}
    {R : Type*} [AddCommMonoid R] (T : ∀ i, G i → R) (y : PiLp 2 G) :
    directSumMap T y = ∑ i, T i (y i) := by rfl

/-- For a proper lower semicontinuous convex function $f \in \Gamma_0(H)$ on a real Hilbert space,
the graph inverse of $\partial f$ coincides with the subdifferential of its conjugate:
$(\partial f)^{-1} = \partial f^*$. -/
theorem subdifferential_opInv_eq_fenchelConjugate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} (hf : InGamma0 f) :
    opInv (TauCeti.subdifferential (innerₗ H) f) =
      TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) := by
  ext u x; exact hf.mem_subdifferential_fenchelConjugate_iff.symm

/-- The Legendre–Fenchel conjugate of the indicator function $\iota_C$ is the support function
$\sigma_C$. -/
theorem fenchelConjugate_charIndicator_eq_supportFun {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (C : Set H) :
    TauCeti.fenchelConjugate (innerₗ H) (charIndicator C) = supportFun (innerₗ H) C :=
  fenchelConjugate_charIndicator (innerₗ H) C

/-- For any nonempty subset $C \subseteq H$, the infimal convolution $\iota_C \mathbin{\square}
\|\cdot\|$ equals the distance function $x \mapsto d_C(x)$. -/
theorem infConv_charIndicator_norm_eq_infDist {H : Type*} [SeminormedAddCommGroup H]
    {C : Set H} (hC : C.Nonempty) (x : H) :
    infConv (charIndicator C) (fun z : H ↦ (‖z‖ : EReal)) x = (Metric.infDist x C : EReal) := by
  refine le_antisymm ?_ (le_infConv_iff.mpr fun y ↦ ?_)
  · have ⟨y₀, hy₀⟩ := hC
    have htop : infConv (charIndicator C) (fun z : H ↦ (‖z‖ : EReal)) x ≠ ⊤ := by
      refine ne_top_of_le_ne_top (EReal.coe_ne_top ‖x - y₀‖) ?_
      simpa [charIndicator_of_mem hy₀] using
        infConv_le_add (charIndicator C) (fun z : H ↦ (‖z‖ : EReal)) x y₀
    have hbot : infConv (charIndicator C) (fun z : H ↦ (‖z‖ : EReal)) x ≠ ⊥ := by
      refine ne_bot_of_le_ne_bot EReal.zero_ne_bot (le_infConv_iff.mpr fun y ↦ ?_)
      exact add_nonneg (charIndicator_nonneg C y) (EReal.coe_nonneg.mpr (norm_nonneg _))
    lift infConv (charIndicator C) (fun z : H ↦ (‖z‖ : EReal)) x to ℝ using ⟨htop, hbot⟩ with r hr
    rw [EReal.coe_le_coe_iff]
    refine (Metric.le_infDist hC).mpr fun y hy ↦ ?_
    rw [dist_eq_norm, ← EReal.coe_le_coe_iff, hr]
    simpa [charIndicator_of_mem hy] using
      infConv_le_add (charIndicator C) (fun z : H ↦ (‖z‖ : EReal)) x y
  · by_cases hy : y ∈ C
    · rw [charIndicator_of_mem hy, zero_add, EReal.coe_le_coe_iff, ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hy
    · rw [charIndicator_of_notMem hy, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- Variational characterization of the variable-metric proximity operator $\mathrm{prox}_f^U$ for
$U \in \mathcal{P}_\alpha(H)$ ($\alpha > 0$) and $f \in \Gamma_0(H)$. -/
theorem eq_metricProx_iff_isMinOn_of_inPosSelfAdjointCone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {α : ℝ} (hα : 0 < α) {U : H →L[ℝ] H}
    (hU : InPosSelfAdjointCone α U) {f : H → EReal} (hf : InGamma0 f) {x y : H} :
    y = metricProx U f x ↔
      IsMinOn (fun z : H ↦ f z + (((2 : ℝ)⁻¹ * metricNorm U (x - z) ^ 2 : ℝ) : EReal))
        Set.univ y :=
  eq_metricProx_iff_isMinOn ⟨U, α, hα, hU⟩ hf

/-- Preconditioned resolvent representation $\mathrm{prox}_f^U = J_{U^{-1}\partial f}$ for
$U \in \mathcal{P}_\alpha(H)$ ($\alpha > 0$) and $f \in \Gamma_0(H)$. -/
theorem metricProx_eq_resolvent_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {α : ℝ} (hα : 0 < α) {U : H →L[ℝ] H}
    (hU : InPosSelfAdjointCone α U) {f : H → EReal} (hf : InGamma0 f) (x : H) :
    metricProx U f x =
      resolvent (fun z ↦ posConeInv U '' TauCeti.subdifferential (innerₗ H) f z) 1 x :=
  metricProx_eq_resolvent_posConeInv_subdifferential ⟨U, α, hα, hU⟩ hf x

/-- Variable-metric projector representation $P_C^U = \mathrm{prox}_{\iota_C}^U$. -/
theorem metricProjector_eq_metricProx_charIndicator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U : H →L[ℝ] H) (C : Set H) (x : H) :
    metricProjector U C x = metricProx U (charIndicator C) x :=
  metricProjector_def U C x

/-- Identity-metric proximity specialization $\mathrm{prox}_f^{\mathrm{Id}} = \mathrm{prox}_f$ for
$f \in \Gamma_0(H)$. -/
theorem metricProx_id_eq_proximalOp_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} (hf : InGamma0 f) (x : H) :
    metricProx (ContinuousLinearMap.id ℝ H) f x = proximalOp f 1 x :=
  metricProx_id_eq_proximalOp hf x

/-! ### Variable-Metric Quasi-Fejér and Monotone Operator Lemmas -/

/-- Unfolding characterization of variable-metric $\phi$-quasi-Fejér monotonicity relative to a
sequence $(W_n)$ in $\mathcal{P}_\alpha(H)$. -/
theorem isVarMetricQuasiFejer_iff_summable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : ℝ → ℝ) (W : ℕ → H →L[ℝ] H) (C : Set H) (x : ℕ → H) :
    IsVarMetricQuasiFejer φ W C x ↔
      ∃ η : ℕ → ℝ, (∀ n, 0 ≤ η n) ∧ Summable η ∧
        ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Summable ε ∧
          ∀ n, φ (metricNorm (W (n + 1)) (x (n + 1) - z)) ≤
            (1 + η n) * φ (metricNorm (W n) (x n - z)) + ε n :=
  isVarMetricQuasiFejer_iff

/-- Loewner order, quadratic lower bound, and operator-norm bound for inverses of self-adjoint
operators satisfying $\alpha \mathrm{Id} \preccurlyeq B \preccurlyeq A \preccurlyeq \mu
\mathrm{Id}$ with $\alpha, \mu > 0$. -/
theorem loewner_inv_properties {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) {A B : H →L[ℝ] H}
    (hA_sa : IsSelfAdjoint A) (hB_sa : IsSelfAdjoint B)
    (hαB : LoewnerLE (α • ContinuousLinearMap.id ℝ H) B) (hBA : LoewnerLE B A)
    (hAμ : LoewnerLE A (μ • ContinuousLinearMap.id ℝ H)) :
    (LoewnerLE (μ⁻¹ • ContinuousLinearMap.id ℝ H) (posConeInv A) ∧
      LoewnerLE (posConeInv A) (posConeInv B) ∧
      LoewnerLE (posConeInv B) (α⁻¹ • ContinuousLinearMap.id ℝ H)) ∧
      (∀ x : H, ‖A‖⁻¹ * ‖x‖ ^ 2 ≤ ⟪posConeInv A x, x⟫_ℝ) ∧
      ‖posConeInv A‖ ≤ α⁻¹ := by
  have hA_cone : InPosSelfAdjointCone α A := ⟨hA_sa, fun x ↦ by
    have h1 := (loewnerLE_trans hαB hBA) x
    simpa only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq] using h1⟩
  exact ⟨loewnerLE_inv_of_bounds hα hμ hA_sa hB_sa hαB hBA hAμ,
    norm_sq_le_opNorm_mul_inner_posConeInv hα hA_cone,
    opNorm_posConeInv_le hα hA_cone⟩

/-- Maximal monotonicity of $U A$ on $H_{U^{-1}}$, $1$-cocoercivity, firm nonexpansiveness, and
nonexpansiveness of $J_{U A}$ on $H_{U^{-1}}$, and the identity
$J_{U A} = (U^{-1} + A)^{-1} \circ U^{-1}$ for maximally monotone $A$ and
$U \in \mathcal{P}_\alpha(H)$ ($\alpha > 0$). -/
theorem preconditioned_resolvent_properties {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {α : ℝ} (hα : 0 < α) {U : H →L[ℝ] H} (hU : InPosSelfAdjointCone α U) :
    let P : PosSelfAdjointOp H := ⟨U, α, hα, hU⟩
    let UA : RenormedHilbert P.inv → Set (RenormedHilbert P.inv) :=
      fun x ↦ (RenormedHilbert.ofBase : H → RenormedHilbert P.inv) '' (U '' A x.toBase)
    IsMaximalMonotone UA ∧
      (IsCocoercive 1 (resolvent UA 1) ∧ IsFirmlyNonexpansive (resolvent UA 1) ∧
        LipschitzWith 1 (resolvent UA 1)) ∧
      ∀ y : H, opInv (opAdd (ofFun (posConeInv U)) A) (posConeInv U y) =
        {resolvent (fun x ↦ U '' A x) 1 y} := by
  let P : PosSelfAdjointOp H := ⟨U, α, hα, hU⟩
  exact ⟨isMaximalMonotone_renormed P hA,
    ⟨isCocoercive_one_resolvent_renormed P hA,
      isFirmlyNonexpansive_resolvent_renormed P hA,
      lipschitzWith_one_resolvent_renormed P hA⟩,
    opInv_opAdd_posConeInv_eq_singleton_resolvent P hA⟩

/-- Deterministic Robbins–Siegmund convergence: any nonnegative real sequence $(\alpha_n)$
satisfying $\alpha_{n+1} \le (1 + \eta_n)\alpha_n + \varepsilon_n$ with nonnegative summable
$(\eta_n)$ and $(\varepsilon_n)$ converges to a nonnegative limit. -/
theorem tendsto_of_le_one_add_mul_add {α η ε : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n)
    (hη : ∀ n, 0 ≤ η n) (hη_sum : Summable η) (hε : ∀ n, 0 ≤ ε n) (hε_sum : Summable ε)
    (hrec : ∀ n, α (n + 1) ≤ (1 + η n) * α n + ε n) :
    ∃ l ≥ 0, Tendsto α atTop (𝓝 l) :=
  (robbins_siegmund_deterministic hα hη (fun _ ↦ le_rfl) hε
    (fun n ↦ by simpa using hrec n) hη_sum hε_sum).2.2.2

/-- For a $\phi$-quasi-Fejér monotone sequence $(x_n)$ relative to $(W_n)$ in
$\mathcal{P}_\alpha(H)$ ($\alpha > 0$) and nonempty $C \subseteq H$ under a strictly increasing
coercive gauge $\phi$, $(\|x_n - z\|_{W_n})$ converges for every $z \in C$ and $(x_n)$ is norm
bounded. -/
theorem quasiFejer_tendsto_and_isBounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {α : ℝ} (hα : 0 < α)
    {φ : ℝ → ℝ} (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hφ_top : Tendsto φ atTop atTop) {W : ℕ → H →L[ℝ] H}
    (hW : ∀ n, InPosSelfAdjointCone α (W n)) {C : Set H} (hC : C.Nonempty)
    {x : ℕ → H} (hx : IsVarMetricQuasiFejer φ W C x) :
    (∀ z ∈ C, ∃ l ≥ 0, Tendsto (fun n ↦ metricNorm (W n) (x n - z)) atTop (𝓝 l)) ∧
      IsBounded (Set.range x) :=
  ⟨fun _ hz ↦ hx.tendsto_metricNorm hα hφ_nn hφ_mono hφ_top hW hz,
    hx.isBounded_range hα hφ_nn hφ_mono hφ_top hW hC⟩

/-- Boundedness, convergence, summability of $(\beta_n)$, and conditional summability of
$(\alpha_n)$ when $\chi \ne 1$ for nonnegative sequences satisfying
$\alpha_{n+1} \le \chi \alpha_n - \beta_n + \varepsilon_n$ with $\chi \in (0, 1]$ and summable
$(\varepsilon_n)$. -/
theorem scalar_recurrence_properties {χ : ℝ} (hχ : χ ∈ Set.Ioc 0 1) {α β ε : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n) (hε : ∀ n, 0 ≤ ε n) (hε_sum : Summable ε)
    (hrec : ∀ n, α (n + 1) ≤ χ * α n - β n + ε n) :
    IsBounded (Set.range α) ∧ (∃ l ≥ 0, Tendsto α atTop (𝓝 l)) ∧
      Summable β ∧ (χ ≠ 1 → Summable α) :=
  combettes_scalar_recurrence hχ hα hβ hε hε_sum hrec

/-- Strong-weak sequential closedness, weak-strong sequential closedness, and strong-strong
topological closedness of the graph $\mathrm{gra}(A)$ of a maximally monotone operator $A$. -/
theorem maximalMonotone_graph_closed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H → Set H} (hA : IsMaximalMonotone A) :
    (∀ (x u : ℕ → H) (x₀ u₀ : H), (∀ n, (x n, u n) ∈ graph A) →
      Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₀)) →
      (x₀, u₀) ∈ graph A) ∧
      (∀ (x u : ℕ → H) (x₀ u₀ : H), (∀ n, (x n, u n) ∈ graph A) →
        Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x₀)) →
        Tendsto u atTop (𝓝 u₀) →
        (x₀, u₀) ∈ graph A) ∧
      IsClosed (graph A) := by
  refine ⟨fun x u x₀ u₀ hmem hx hu ↦ hA.mem_of_tendsto_of_tendsto_toWeakSpace hx hu hmem,
    fun x u x₀ u₀ hmem hx hu ↦ hA.mem_of_tendsto_toWeakSpace_of_tendsto hx hu hmem, ?_⟩
  refine IsSeqClosed.isClosed fun p q hp hlim ↦ hA.mem_of_monotone fun y v hv ↦ ?_
  have hx : Tendsto (fun n ↦ (p n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hlim
  have hu : Tendsto (fun n ↦ (p n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hlim
  have hinner : Tendsto (fun n ↦ ⟪(p n).1 - y, (p n).2 - v⟫_ℝ) atTop
      (𝓝 ⟪q.1 - y, q.2 - v⟫_ℝ) :=
    (hx.sub tendsto_const_nhds).inner (hu.sub tendsto_const_nhds)
  exact ge_of_tendsto hinner (Filter.Eventually.of_forall fun n ↦ hA.isSetMonotone (hp n) hv)

/-- Strong pointwise convergence in $\mathcal{P}_\alpha(H)$ of a norm-bounded operator sequence
$(W_n) \subset \mathcal{P}_\alpha(H)$ ($\alpha > 0$) satisfying either
$W_{n+1} \preccurlyeq (1 + \eta_n) W_n$ or $W_n \preccurlyeq (1 + \eta_n) W_{n+1}$ for a
nonnegative summable sequence $(\eta_n)$. -/
theorem exists_posCone_pointwise_limit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {α : ℝ} (hα : 0 < α)
    {η : ℕ → ℝ} (hη : ∀ n, 0 ≤ η n) (hη_sum : Summable η)
    {W : ℕ → H →L[ℝ] H} (hW : ∀ n, InPosSelfAdjointCone α (W n))
    (hbdd : BddAbove (Set.range fun n ↦ ‖W n‖))
    (hstep : (∀ n, LoewnerLE (W (n + 1)) ((1 + η n) • W n)) ∨
      (∀ n, LoewnerLE (W n) ((1 + η n) • W (n + 1)))) :
    ∃ W_inf : H →L[ℝ] H, InPosSelfAdjointCone α W_inf ∧
      ∀ x : H, Tendsto (fun n ↦ W n x) atTop (𝓝 (W_inf x)) :=
  exists_posSelfAdjointCone_tendsto_of_loewnerLE_one_add hα hη hη_sum hW hbdd hstep

/-- Variable-metric Opial weak convergence criterion: under a strictly increasing coercive gauge
$\phi$ and strong pointwise convergence $W_n \to W_\infty$ in $\mathcal{P}_\alpha(H)$
($\alpha > 0$), a $\phi$-quasi-Fejér monotone sequence $(x_n)$ with respect to a nonempty set $C$
converges weakly to a point in $C$ if and only if every weak sequential cluster point of $(x_n)$
belongs to $C$. -/
theorem quasiFejer_weak_convergence_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {α : ℝ} (hα : 0 < α)
    {φ : ℝ → ℝ} (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hφ_top : Tendsto φ atTop atTop)
    {W : ℕ → H →L[ℝ] H} (hW : ∀ n, InPosSelfAdjointCone α (W n))
    {W_inf : H →L[ℝ] H} (hW_inf : InPosSelfAdjointCone α W_inf)
    (hW_lim : ∀ v : H, Tendsto (fun n ↦ W n v) atTop (𝓝 (W_inf v)))
    {C : Set H} (hC : C.Nonempty) {x : ℕ → H} (hx : IsVarMetricQuasiFejer φ W C x) :
    (∃ x_bar ∈ C, Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar))) ↔
      ∀ z : H, IsWeakSeqClusterPt x z → z ∈ C :=
  hx.exists_mem_tendsto_toWeakSpace_iff_forall_isWeakSeqClusterPt
    hα hφ_nn hφ_mono hφ_top hW hW_inf hW_lim hC

end Preliminaries

end Papers.arxiv_2207_11107
