module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian geometry approach to Deep Neural Networks I. Theoretical foundations",
   arXiv:2201.09656 (v2), https://arxiv.org/abs/2201.09656. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.RiemannianMetric.SingularMetric
public import PaperLib.Geometry.RiemannianMetric.SingularPseudoDist
public import Papers.arxiv_2201_09656.ChainFramework

import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Geometry.Manifold.RegularValue

/-!
# Pullback Singular Metrics, Pseudometric Quotients, and Fiber-Path Equivalence

This module formalizes the first half of Section 4 (*General results*) of Alessandro Benfenati and
Alessio Marta, *A singular Riemannian geometry approach to Deep Neural Networks I. Theoretical
foundations* (`arXiv:2201.09656v2`), under standard Lean axioms.

## Main declarations

* `ManifoldChain.outputSingularMetric`, `ManifoldChain.pullbackMetric`: induced singular Riemannian
  metrics $g^{(i)} = \mathcal{N}_i^* g^{(n)}$ along a manifold chain.
* `ManifoldChain.pseudoLength`, `ManifoldChain.outputCurveLength`, `ManifoldChain.pseudoDist`,
  `ManifoldChain.indistinguishable`, `ManifoldChain.MetricQuotient`, `ManifoldChain.equivClass`:
  pseudolengths $\ell_i$, pseudodistances $\delta_i$, metric quotients $M_i / {\sim_i}$, and
  equivalence classes.
* `ManifoldChain.pseudoLength_transitionMap_comp`,
  `ManifoldChain.pseudoLength_eq_outputCurveLength_tailMap`,
  `ManifoldChain.metricQuotient_topological_properties`,
  `ManifoldChain.tailMap_eq_of_indistinguishable`: pseudolength invariance, quotient topology, and
  constancy of $\mathcal{N}_i$ on equivalence classes.
* `ManifoldChain.FiberPathEquiv`, `ManifoldChain.NullCurveEquiv`,
  `ManifoldChain.indistinguishable_of_fiberPathEquiv`,
  `ManifoldChain.nullCurveEquiv_iff_fiberPathEquiv`,
  `ManifoldChain.indistinguishable_iff_fiberPathEquiv_of_isSubmersion`: fiber-path equivalence
  $\sim_{\mathcal{N}_i}$, null-curve equivalence, and connected-fiber submersion equivalence.

## Source correspondence

* `\label{def_pseudometric}`: `ManifoldChain.pseudoLength`, `ManifoldChain.pseudoDist`,
  `ManifoldChain.MetricQuotient`, `ManifoldChain.metricQuotientMk`.
* `\label{prop:leghts_relation_every_manifold}` (Proposition 1):
  `ManifoldChain.pseudoLength_transitionMap_comp`.
* `\label{prop:leghts_relation}` (Corollary 1):
  `ManifoldChain.pseudoLength_eq_outputCurveLength_tailMap`.
* Proposition 2: `ManifoldChain.metricQuotient_topological_properties`.
* `\label{prop_neural_map_equivalence_1}` (Proposition 3):
  `ManifoldChain.tailMap_eq_of_indistinguishable`,
  `ManifoldChain.networkMap_eq_of_indistinguishable`.
* `\label{prop:same_quotient}` (Proposition 4) and Corollary 2:
  `ManifoldChain.indistinguishable_of_fiberPathEquiv`,
  `ManifoldChain.nullCurveEquiv_iff_fiberPathEquiv`,
  `ManifoldChain.indistinguishable_iff_fiberPathEquiv_of_isSubmersion`,
  `ManifoldChain.fiberPathQuotientEquivMetricQuotient_of_isSubmersion`.
* `\label{prop_neural_map_equivalence_2}` (Corollary 3):
  `ManifoldChain.indistinguishable_of_contMDiffOn_tailMap_const`.
-/

public noncomputable section

open Bundle Filter Function Manifold Set Topology
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2201_09656

namespace ManifoldChain

variable {n : ℕ} (C : ManifoldChain n)

/-! ### Induced Pullback Metrics, Pseudolength, Pseudodistance, and Metric Quotient -/

/-- The output Riemannian metric $g^{(n)}$ on $M_n$ viewed as a $C^\infty$ singular metric. -/
def outputSingularMetric :
    Manifold.SingularRiemannianMetric (eucModel (C.dim (Fin.last n))) ∞
      (C.manifold (Fin.last n)) :=
  Manifold.SingularRiemannianMetric.ofRiemannianMetric C.outputMetric
theorem outputSingularMetric_def :
    C.outputSingularMetric =
      Manifold.SingularRiemannianMetric.ofRiemannianMetric C.outputMetric := by rfl
@[simp] theorem outputSingularMetric_form (x : C.manifold (Fin.last n))
    (v w : TangentSpace (eucModel (C.dim (Fin.last n))) x) :
    C.outputSingularMetric.form x v w = C.outputMetric.inner x v w := by
  rw [outputSingularMetric_def, Manifold.SingularRiemannianMetric.ofRiemannianMetric_form]

/-- Positive definiteness of the output metric $g^{(n)}$ on $M_n$. -/
theorem isPosDef_outputSingularMetric : C.outputSingularMetric.IsPosDef := by
  rw [outputSingularMetric_def]
  exact Manifold.SingularRiemannianMetric.isPosDef_ofRiemannianMetric C.outputMetric

/-- The induced singular Riemannian metric $g^{(i)} = \mathcal{N}_i^* g^{(n)}$ on $M_i$ obtained
by pulling back the output metric along the tail map $\mathcal{N}_i : M_i \to M_n$. -/
def pullbackMetric (i : Fin (n + 1)) :
    Manifold.SingularRiemannianMetric (eucModel (C.dim i)) ∞ (C.manifold i) :=
  C.outputSingularMetric.pullback (C.tailMap i) ((C.contMDiff_tailMap i).of_le (by simp))
theorem pullbackMetric_def (i : Fin (n + 1)) :
    C.pullbackMetric i =
      C.outputSingularMetric.pullback (C.tailMap i) ((C.contMDiff_tailMap i).of_le (by simp)) := by
  rfl

@[simp] theorem pullbackMetric_form (i : Fin (n + 1)) (x : C.manifold i)
    (v w : TangentSpace (eucModel (C.dim i)) x) :
    (C.pullbackMetric i).form x v w =
      C.outputMetric.inner (C.tailMap i x)
        (mfderiv (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) (C.tailMap i) x v)
        (mfderiv (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) (C.tailMap i) x w) := by
  rw [pullbackMetric_def, Manifold.SingularRiemannianMetric.pullback_form,
    outputSingularMetric_form]

@[simp] theorem pullbackMetric_seminorm (i : Fin (n + 1)) (x : C.manifold i)
    (v : TangentSpace (eucModel (C.dim i)) x) :
    (C.pullbackMetric i).seminorm x v =
      C.outputSingularMetric.seminorm (C.tailMap i x)
        (mfderiv (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) (C.tailMap i) x v) := by
  rw [pullbackMetric_def, Manifold.SingularRiemannianMetric.pullback_seminorm]

@[simp] theorem pullbackMetric_last : C.pullbackMetric (Fin.last n) = C.outputSingularMetric := by
  rw [pullbackMetric_def]; ext x v w
  rw [Manifold.SingularRiemannianMetric.pullback_form, C.tailMap_last, mfderiv_id,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, id_eq]

/-- Functoriality along composite transition maps: $g^{(i)}$ equals the pullback of $g^{(k)}$
along $\Lambda_k \circ \cdots \circ \Lambda_{i+1}$ for $i \le k$. -/
theorem pullbackMetric_eq_pullback_transitionMap {i k : Fin (n + 1)} (hik : i ≤ k) :
    C.pullbackMetric i =
      (C.pullbackMetric k).pullback (C.transitionMap i k hik)
        ((C.contMDiff_transitionMap i k hik).of_le (by simp)) := by
  rw [pullbackMetric_def, pullbackMetric_def,
    ← C.outputSingularMetric.pullback_comp (C.tailMap k) (C.transitionMap i k hik)
      ((C.contMDiff_tailMap k).of_le (by simp))
      ((C.contMDiff_transitionMap i k hik).of_le (by simp))]
  ext x v w; rw [Manifold.SingularRiemannianMetric.pullback_form,
    Manifold.SingularRiemannianMetric.pullback_form, C.tailMap_comp_transitionMap hik]

/-- Single-step pullback relation $g^{(m)} = \Lambda_{m+1}^* g^{(m+1)}$. -/
theorem pullbackMetric_castSucc_eq_pullback_layer (m : Fin n) :
    C.pullbackMetric m.castSucc =
      (C.pullbackMetric m.succ).pullback (C.layer m) ((C.contMDiff_layer m).of_le (by simp)) := by
  ext x v w; rw [C.pullbackMetric_eq_pullback_transitionMap (Fin.castSucc_le_succ m),
    Manifold.SingularRiemannianMetric.pullback_form,
    Manifold.SingularRiemannianMetric.pullback_form, C.transitionMap_succ m]

/-- At every $x \in M_i$, $\ker g^{(i)}_x$ coincides with $\ker d(\mathcal{N}_i)_x$. -/
theorem mem_nullSubspace_pullbackMetric_iff (i : Fin (n + 1)) (x : C.manifold i)
    (v : TangentSpace (eucModel (C.dim i)) x) :
    v ∈ (C.pullbackMetric i).nullSubspace x ↔
      mfderiv (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) (C.tailMap i) x v = 0 := by
  rw [pullbackMetric_def]
  exact C.outputSingularMetric.mem_nullSubspace_pullback_iff C.isPosDef_outputSingularMetric
    ((C.contMDiff_tailMap i).of_le (by simp)) x v

/-- Pseudolength $\ell_i(\gamma)$ of a curve $\gamma : \mathbb{R} \to M_i$ over $[0, 1]$. -/
def pseudoLength (i : Fin (n + 1)) (γ : ℝ → C.manifold i) : ℝ :=
  (C.pullbackMetric i).pseudoLength γ 0 1
theorem pseudoLength_def (i : Fin (n + 1)) (γ : ℝ → C.manifold i) :
    C.pseudoLength i γ = (C.pullbackMetric i).pseudoLength γ 0 1 := by rfl
theorem pseudoLength_nonneg (i : Fin (n + 1)) (γ : ℝ → C.manifold i) : 0 ≤ C.pseudoLength i γ :=
  (C.pullbackMetric i).pseudoLength_nonneg γ 0 1

/-- Output curve length $L_n(\Gamma)$ on $M_n$ over $[0, 1]$ with respect to $g^{(n)}$. -/
def outputCurveLength (Γ : ℝ → C.manifold (Fin.last n)) : ℝ :=
  C.outputSingularMetric.pseudoLength Γ 0 1
theorem outputCurveLength_def (Γ : ℝ → C.manifold (Fin.last n)) :
    C.outputCurveLength Γ = C.outputSingularMetric.pseudoLength Γ 0 1 := by rfl
@[simp] theorem pseudoLength_last (Γ : ℝ → C.manifold (Fin.last n)) :
    C.pseudoLength (Fin.last n) Γ = C.outputCurveLength Γ := by
  rw [pseudoLength_def, pullbackMetric_last, outputCurveLength_def]

/-- For a piecewise $C^1$ curve $\Gamma$ on $M_n$, `outputCurveLength Γ` agrees with the real
part of `Manifold.pathELength` for $g^{(n)}$. -/
theorem outputCurveLength_eq_toReal_pathELength {Γ : ℝ → C.manifold (Fin.last n)}
    (hΓ : TauCeti.Manifold.IsPiecewiseContMDiffOn (eucModel (C.dim (Fin.last n))) 1 Γ 0 1) :
    C.outputCurveLength Γ =
      (let _ : RiemannianBundle
          (fun x : C.manifold (Fin.last n) ↦ TangentSpace (eucModel (C.dim (Fin.last n))) x) :=
        ⟨C.outputMetric.toRiemannianMetric⟩
       Manifold.pathELength (eucModel (C.dim (Fin.last n))) Γ 0 1).toReal := by
  rw [outputCurveLength_def, outputSingularMetric_def]
  exact Manifold.SingularRiemannianMetric.pseudoLength_ofRiemannianMetric_eq_toReal_pathELength
    C.outputMetric hΓ

/-- Pseudodistance $\delta_i(x, y)$ on $M_i$ induced by $g^{(i)}$. -/
def pseudoDist (i : Fin (n + 1)) (x y : C.manifold i) : ℝ := (C.pullbackMetric i).pseudoDist x y
theorem pseudoDist_def (i : Fin (n + 1)) (x y : C.manifold i) :
    C.pseudoDist i x y = (C.pullbackMetric i).pseudoDist x y := by rfl
@[simp] theorem pseudoDist_self (i : Fin (n + 1)) (x : C.manifold i) : C.pseudoDist i x x = 0 :=
  (C.pullbackMetric i).pseudoDist_self x
theorem pseudoDist_comm (i : Fin (n + 1)) (x y : C.manifold i) :
    C.pseudoDist i x y = C.pseudoDist i y x := (C.pullbackMetric i).pseudoDist_comm x y
theorem pseudoDist_nonneg (i : Fin (n + 1)) (x y : C.manifold i) : 0 ≤ C.pseudoDist i x y :=
  (C.pullbackMetric i).pseudoDist_nonneg x y
theorem pseudoDist_triangle (i : Fin (n + 1)) (x y z : C.manifold i) :
    C.pseudoDist i x z ≤ C.pseudoDist i x y + C.pseudoDist i y z :=
  (C.pullbackMetric i).pseudoDist_triangle x y z
theorem pseudoDist_le_pseudoLength (i : Fin (n + 1)) {γ : ℝ → C.manifold i} {x y : C.manifold i}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn (eucModel (C.dim i)) 1 γ 0 1)
    (h0 : γ 0 = x) (h1 : γ 1 = y) : C.pseudoDist i x y ≤ C.pseudoLength i γ :=
  (C.pullbackMetric i).pseudoDist_le_pseudoLength hγ h0 h1

/-- Transition maps do not increase pseudodistance. -/
theorem le_pseudoDist_transitionMap {i k : Fin (n + 1)} (hik : i ≤ k) (x y : C.manifold i) :
    C.pseudoDist k (C.transitionMap i k hik x) (C.transitionMap i k hik y) ≤
      C.pseudoDist i x y := by
  rw [pseudoDist_def, pseudoDist_def, C.pullbackMetric_eq_pullback_transitionMap hik]
  exact (C.pullbackMetric k).le_pseudoDist_pullback (C.transitionMap i k hik)
    ((C.contMDiff_transitionMap i k hik).of_le (by simp)) x y

/-- Tail maps do not increase pseudodistance. -/
theorem le_pseudoDist_tailMap (i : Fin (n + 1)) (x y : C.manifold i) :
    C.pseudoDist (Fin.last n) (C.tailMap i x) (C.tailMap i y) ≤ C.pseudoDist i x y := by
  simpa only [C.tailMap_def] using C.le_pseudoDist_transitionMap (Fin.le_last i) x y

/-- On $M_n$, vanishing pseudodistance characterizes equality of points. -/
@[simp] theorem pseudoDist_last_eq_zero_iff (x y : C.manifold (Fin.last n)) :
    C.pseudoDist (Fin.last n) x y = 0 ↔ x = y := by
  rw [pseudoDist_def, pullbackMetric_last, outputSingularMetric_def]
  exact Manifold.SingularRiemannianMetric.pseudoDist_ofRiemannianMetric_eq_zero_iff
    C.outputMetric x y

/-- Metric indistinguishability relation $x \sim_i y \iff \delta_i(x, y) = 0$ on $M_i$. -/
def indistinguishable (i : Fin (n + 1)) (x y : C.manifold i) : Prop := C.pseudoDist i x y = 0
theorem indistinguishable_def (i : Fin (n + 1)) (x y : C.manifold i) :
    C.indistinguishable i x y = (C.pseudoDist i x y = 0) := by rfl
@[simp] theorem indistinguishable_iff (i : Fin (n + 1)) (x y : C.manifold i) :
    C.indistinguishable i x y ↔ C.pseudoDist i x y = 0 := by rfl
theorem indistinguishable_refl (i : Fin (n + 1)) (x : C.manifold i) :
    C.indistinguishable i x x := C.pseudoDist_self i x
theorem indistinguishable_symm (i : Fin (n + 1)) {x y : C.manifold i}
    (h : C.indistinguishable i x y) : C.indistinguishable i y x := by
  rw [indistinguishable_iff, C.pseudoDist_comm i y x]; exact (C.indistinguishable_iff i x y).mp h
theorem indistinguishable_trans (i : Fin (n + 1)) {x y z : C.manifold i}
    (hxy : C.indistinguishable i x y) (hyz : C.indistinguishable i y z) :
    C.indistinguishable i x z := by
  rw [indistinguishable_iff] at hxy hyz ⊢
  exact le_antisymm ((C.pseudoDist_triangle i x y z).trans_eq (by rw [hxy, hyz, add_zero]))
    (C.pseudoDist_nonneg i x z)

/-- Setoid on $M_i$ induced by $\sim_i$. -/
def indistinguishableSetoid (i : Fin (n + 1)) : Setoid (C.manifold i) :=
  (C.pullbackMetric i).indistinguishableSetoid
theorem indistinguishableSetoid_def (i : Fin (n + 1)) :
    C.indistinguishableSetoid i = (C.pullbackMetric i).indistinguishableSetoid := by rfl
@[simp] theorem indistinguishableSetoid_rel (i : Fin (n + 1)) (x y : C.manifold i) :
    C.indistinguishableSetoid i x y ↔ C.indistinguishable i x y := by
  rw [indistinguishableSetoid_def, indistinguishable_iff, pseudoDist_def]
  exact (C.pullbackMetric i).indistinguishableSetoid_rel x y

/-- Metric identification quotient $M_i / {\sim_i}$. -/
abbrev MetricQuotient (i : Fin (n + 1)) : Type _ := (C.pullbackMetric i).MetricQuotient

/-- Canonical quotient projection $\pi_i : M_i \to M_i / {\sim_i}$. -/
def metricQuotientMk (i : Fin (n + 1)) : C.manifold i → C.MetricQuotient i :=
  (C.pullbackMetric i).metricQuotientMk
theorem metricQuotientMk_def (i : Fin (n + 1)) :
    C.metricQuotientMk i = (C.pullbackMetric i).metricQuotientMk := by rfl
@[simp] theorem dist_metricQuotientMk (i : Fin (n + 1)) (x y : C.manifold i) :
    dist (C.metricQuotientMk i x) (C.metricQuotientMk i y) = C.pseudoDist i x y := by
  rw [metricQuotientMk_def, pseudoDist_def]; exact (C.pullbackMetric i).dist_metricQuotientMk x y
@[simp] theorem metricQuotientMk_eq_iff (i : Fin (n + 1)) (x y : C.manifold i) :
    C.metricQuotientMk i x = C.metricQuotientMk i y ↔ C.indistinguishable i x y := by
  rw [metricQuotientMk_def, indistinguishable_iff, pseudoDist_def]
  exact (C.pullbackMetric i).metricQuotientMk_eq_iff x y
theorem continuous_metricQuotientMk (i : Fin (n + 1)) : Continuous (C.metricQuotientMk i) := by
  rw [metricQuotientMk_def]; exact (C.pullbackMetric i).continuous_metricQuotientMk
theorem surjective_metricQuotientMk (i : Fin (n + 1)) : Surjective (C.metricQuotientMk i) := by
  rw [metricQuotientMk_def]; exact (C.pullbackMetric i).surjective_metricQuotientMk

/-- Equivalence class $[x]_i = \{y \in M_i \mid x \sim_i y\}$ of $x \in M_i$. -/
def equivClass (i : Fin (n + 1)) (x : C.manifold i) : Set (C.manifold i) :=
  {y | C.indistinguishable i x y}
theorem equivClass_def (i : Fin (n + 1)) (x : C.manifold i) :
    C.equivClass i x = {y | C.indistinguishable i x y} := by rfl
@[simp] theorem mem_equivClass_iff (i : Fin (n + 1)) (x y : C.manifold i) :
    y ∈ C.equivClass i x ↔ C.indistinguishable i x y := by rfl
theorem self_mem_equivClass (i : Fin (n + 1)) (x : C.manifold i) : x ∈ C.equivClass i x :=
  C.indistinguishable_refl i x
theorem equivClass_eq_preimage_metricQuotientMk (i : Fin (n + 1)) (x : C.manifold i) :
    C.equivClass i x = C.metricQuotientMk i ⁻¹' {C.metricQuotientMk i x} := by
  ext y; simp only [mem_equivClass_iff, mem_preimage, mem_singleton_iff, metricQuotientMk_eq_iff]
  exact ⟨C.indistinguishable_symm i, C.indistinguishable_symm i⟩

/-! ### Invariance of Pseudolength, Quotient Topology, and Constancy of Tail Maps -/

/-- For every piecewise $C^1$ curve $\gamma : [0, 1] \to M_i$ and every $k \ge i$,
$\ell_i(\gamma) = \ell_k(\Lambda_k \circ \cdots \circ \Lambda_{i+1} \circ \gamma)$. -/
theorem pseudoLength_transitionMap_comp {i k : Fin (n + 1)} (hik : i ≤ k) {γ : ℝ → C.manifold i}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn (eucModel (C.dim i)) 1 γ 0 1) :
    C.pseudoLength i γ = C.pseudoLength k (C.transitionMap i k hik ∘ γ) := by
  rw [pseudoLength_def, pseudoLength_def, C.pullbackMetric_eq_pullback_transitionMap hik]
  exact (C.pullbackMetric k).pseudoLength_pullback (C.transitionMap i k hik)
    ((C.contMDiff_transitionMap i k hik).of_le (by simp)) hγ

/-- For every piecewise $C^1$ curve $\gamma : [0, 1] \to M_i$, $\ell_i(\gamma) =
L_n(\mathcal{N}_i \circ \gamma)$. -/
theorem pseudoLength_eq_outputCurveLength_tailMap (i : Fin (n + 1)) {γ : ℝ → C.manifold i}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn (eucModel (C.dim i)) 1 γ 0 1) :
    C.pseudoLength i γ = C.outputCurveLength (C.tailMap i ∘ γ) := by
  rw [← C.pseudoLength_last, C.tailMap_def]
  exact C.pseudoLength_transitionMap_comp (Fin.le_last i) hγ

/-- Openness of $\pi_i : (M_i, \delta_i) \to M_i / {\sim_i}$, together with openness,
path-connectedness, Hausdorff and $T_3$ separation, and second-countability of $M_i / {\sim_i}$. -/
theorem metricQuotient_topological_properties (i : Fin (n + 1)) :
    @IsOpenMap (C.manifold i) (C.MetricQuotient i)
        (C.pullbackMetric i).pseudoMetricSpace.toUniformSpace.toTopologicalSpace _
        (C.metricQuotientMk i) ∧
      IsOpen (Set.univ : Set (C.MetricQuotient i)) ∧ PathConnectedSpace (C.MetricQuotient i) ∧
      T2Space (C.MetricQuotient i) ∧ T3Space (C.MetricQuotient i) ∧
      SecondCountableTopology (C.MetricQuotient i) := by
  rw [metricQuotientMk_def]
  exact ⟨(C.pullbackMetric i).isOpenMap_metricQuotientMk_pseudoMetric, isOpen_univ,
    inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- If $p \sim_i q$ in $M_i$, then $\mathcal{N}_i(p) = \mathcal{N}_i(q)$. -/
theorem tailMap_eq_of_indistinguishable (i : Fin (n + 1)) {p q : C.manifold i}
    (hpq : C.indistinguishable i p q) : C.tailMap i p = C.tailMap i q := by
  rw [← C.pseudoDist_last_eq_zero_iff]
  exact le_antisymm
    ((C.le_pseudoDist_tailMap i p q).trans_eq ((C.indistinguishable_iff i p q).mp hpq))
    (C.pseudoDist_nonneg (Fin.last n) _ _)

/-- Indistinguishable inputs in $M_0$ produce identical network outputs $\mathcal{N}(p) =
\mathcal{N}(q)$. -/
theorem networkMap_eq_of_indistinguishable {p q : C.manifold 0}
    (hpq : C.indistinguishable 0 p q) : C.networkMap p = C.networkMap q := by
  simpa only [C.tailMap_zero] using C.tailMap_eq_of_indistinguishable 0 hpq

/-! ### Fiber-Path Equivalence, Null Curves, and Connected-Fiber Submersions -/

/-- Fiber-path equivalence $x \sim_{\mathcal{N}_i} y$ on $M_i$: $x$ and $y$ are joined by a
piecewise $C^1$ curve $\gamma : [0, 1] \to M_i$ along which $\mathcal{N}_i \circ \gamma$ is
constant. -/
def FiberPathEquiv (i : Fin (n + 1)) (x y : C.manifold i) : Prop :=
  ∃ γ : ℝ → C.manifold i, TauCeti.Manifold.IsPiecewiseContMDiffOn (eucModel (C.dim i)) 1 γ 0 1 ∧
    γ 0 = x ∧ γ 1 = y ∧ ∀ s ∈ Icc (0 : ℝ) 1, C.tailMap i (γ s) = C.tailMap i x
theorem fiberPathEquiv_def (i : Fin (n + 1)) (x y : C.manifold i) :
    C.FiberPathEquiv i x y ↔
      ∃ γ : ℝ → C.manifold i,
        TauCeti.Manifold.IsPiecewiseContMDiffOn (eucModel (C.dim i)) 1 γ 0 1 ∧
          γ 0 = x ∧ γ 1 = y ∧ ∀ s ∈ Icc (0 : ℝ) 1, C.tailMap i (γ s) = C.tailMap i x := by rfl

theorem tailMap_eq_of_fiberPathEquiv (i : Fin (n + 1)) {x y : C.manifold i}
    (h : C.FiberPathEquiv i x y) : C.tailMap i x = C.tailMap i y := by
  rcases h with ⟨γ, _, _, h1, hconst⟩
  exact (hconst 1 ⟨zero_le_one, le_rfl⟩).symm.trans (congrArg (C.tailMap i) h1)

theorem fiberPathEquiv_refl (i : Fin (n + 1)) (x : C.manifold i) : C.FiberPathEquiv i x x :=
  ⟨fun _ ↦ x, TauCeti.Manifold.IsPiecewiseContMDiffOn.of_contMDiffOn zero_lt_one contMDiffOn_const,
    rfl, rfl, fun _ _ ↦ rfl⟩

theorem fiberPathEquiv_symm (i : Fin (n + 1)) {x y : C.manifold i}
    (h : C.FiberPathEquiv i x y) : C.FiberPathEquiv i y x := by
  have hxy := C.tailMap_eq_of_fiberPathEquiv i h; rcases h with ⟨γ, hγ, h0, h1, hconst⟩
  refine ⟨fun t ↦ γ (0 + 1 - t), Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_rev hγ,
    by simpa using h1, by simpa using h0, fun s hs ↦
      (hconst (0 + 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).trans hxy⟩

theorem fiberPathEquiv_trans (i : Fin (n + 1)) {x y z : C.manifold i}
    (hxy : C.FiberPathEquiv i x y) (hyz : C.FiberPathEquiv i y z) :
    C.FiberPathEquiv i x z := by
  have htxy := C.tailMap_eq_of_fiberPathEquiv i hxy
  rcases hxy with ⟨γ₁, hγ₁, h10, h11, hc₁⟩; rcases hyz with ⟨γ₂, hγ₂, h20, h21, hc₂⟩
  refine ⟨Manifold.SingularRiemannianMetric.concatPath γ₁ γ₂,
    Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_concatPath hγ₁ hγ₂
      (h11.trans h20.symm), by simp [h10], by simp [h21], fun s hs ↦ ?_⟩
  rw [Manifold.SingularRiemannianMetric.concatPath_def]; split_ifs with hle
  · exact hc₁ (2 * s) ⟨by linarith [hs.1], by linarith [hle]⟩
  · push Not at hle; exact (hc₂ (2 * s - 1) ⟨by linarith [hle], by linarith [hs.2]⟩).trans htxy.symm

/-- Equivalence setoid on $M_i$ defined by fiber-path equivalence $\sim_{\mathcal{N}_i}$. -/
def fiberPathEquivSetoid (i : Fin (n + 1)) : Setoid (C.manifold i) where
  r := C.FiberPathEquiv i
  iseqv := ⟨C.fiberPathEquiv_refl i, fun h ↦ C.fiberPathEquiv_symm i h,
    fun h₁ h₂ ↦ C.fiberPathEquiv_trans i h₁ h₂⟩
@[simp] theorem fiberPathEquivSetoid_rel (i : Fin (n + 1)) (x y : C.manifold i) :
    C.fiberPathEquivSetoid i x y ↔ C.FiberPathEquiv i x y := by rfl

/-- Quotient space $M_i / {\sim_{\mathcal{N}_i}}$ modulo fiber-path equivalence. -/
abbrev FiberPathQuotient (i : Fin (n + 1)) : Type _ := Quotient (C.fiberPathEquivSetoid i)

/-- Canonical quotient map $M_i \to M_i / {\sim_{\mathcal{N}_i}}$. -/
def fiberPathQuotientMk (i : Fin (n + 1)) : C.manifold i → C.FiberPathQuotient i :=
  Quotient.mk (C.fiberPathEquivSetoid i)
theorem fiberPathQuotientMk_def (i : Fin (n + 1)) :
    C.fiberPathQuotientMk i = Quotient.mk (C.fiberPathEquivSetoid i) := by rfl
@[simp] theorem fiberPathQuotientMk_eq_iff (i : Fin (n + 1)) (x y : C.manifold i) :
    C.fiberPathQuotientMk i x = C.fiberPathQuotientMk i y ↔ C.FiberPathEquiv i x y := by
  rw [fiberPathQuotientMk_def, Quotient.eq]; exact C.fiberPathEquivSetoid_rel i x y
theorem surjective_fiberPathQuotientMk (i : Fin (n + 1)) :
    Surjective (C.fiberPathQuotientMk i) := by
  rw [fiberPathQuotientMk_def]; exact Quotient.mk_surjective

/-- Null-curve equivalence on $M_i$: $x$ and $y$ are joined by a piecewise $C^1$ curve of zero
pseudolength $\ell_i(\gamma) = 0$. -/
def NullCurveEquiv (i : Fin (n + 1)) (x y : C.manifold i) : Prop :=
  ∃ γ : ℝ → C.manifold i, TauCeti.Manifold.IsPiecewiseContMDiffOn (eucModel (C.dim i)) 1 γ 0 1 ∧
    γ 0 = x ∧ γ 1 = y ∧ C.pseudoLength i γ = 0
theorem nullCurveEquiv_def (i : Fin (n + 1)) (x y : C.manifold i) :
    C.NullCurveEquiv i x y ↔
      ∃ γ : ℝ → C.manifold i,
        TauCeti.Manifold.IsPiecewiseContMDiffOn (eucModel (C.dim i)) 1 γ 0 1 ∧
          γ 0 = x ∧ γ 1 = y ∧ C.pseudoLength i γ = 0 := by rfl

/-- Every curve in $M_i$ along which $\mathcal{N}_i$ is constant on $[0, 1]$ has zero
pseudolength. -/
theorem pseudoLength_eq_zero_of_tailMap_const (i : Fin (n + 1)) {γ : ℝ → C.manifold i}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn (eucModel (C.dim i)) 1 γ 0 1)
    {a : C.manifold (Fin.last n)} (hconst : ∀ s ∈ Icc (0 : ℝ) 1, C.tailMap i (γ s) = a) :
    C.pseudoLength i γ = 0 := by
  rw [C.pseudoLength_eq_outputCurveLength_tailMap i hγ, outputCurveLength_def]
  have heq : EqOn (C.tailMap i ∘ γ) (fun _ : ℝ ↦ a) (Icc 0 1) := fun s hs ↦ hconst s hs
  rw [C.outputSingularMetric.pseudoLength_congr heq,
    Manifold.SingularRiemannianMetric.pseudoLength_def]
  simp [mfderiv_const]

/-- Unconditional characterization of null curves: $x$ and $y$ are joined by a piecewise $C^1$
null curve in $M_i$ if and only if $x \sim_{\mathcal{N}_i} y$. -/
theorem nullCurveEquiv_iff_fiberPathEquiv (i : Fin (n + 1)) (x y : C.manifold i) :
    C.NullCurveEquiv i x y ↔ C.FiberPathEquiv i x y := by
  refine ⟨?_, fun ⟨γ, hγ, h0, h1, hconst⟩ ↦
    ⟨γ, hγ, h0, h1, C.pseudoLength_eq_zero_of_tailMap_const i hγ hconst⟩⟩
  rintro ⟨γ, hγ, h0, h1, hlen⟩; refine ⟨γ, hγ, h0, h1, ?_⟩
  rw [C.pseudoLength_eq_outputCurveLength_tailMap i hγ, outputCurveLength_def] at hlen
  have hγN := Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_comp_contMDiff hγ
    ((C.contMDiff_tailMap i).of_le (by simp))
  exact fun s hs ↦ by
    simpa [h0] using C.outputSingularMetric.eqOn_const_of_pseudoLength_eq_zero
      C.isPosDef_outputSingularMetric hγN hlen s hs

/-- Unconditional backward direction: $x \sim_{\mathcal{N}_i} y \implies x \sim_i y$. -/
theorem indistinguishable_of_fiberPathEquiv (i : Fin (n + 1)) {x y : C.manifold i}
    (h : C.FiberPathEquiv i x y) : C.indistinguishable i x y := by
  rcases (C.nullCurveEquiv_iff_fiberPathEquiv i x y).mpr h with ⟨γ, hγ, h0, h1, hlen⟩
  rw [indistinguishable_iff]
  exact le_antisymm ((C.pseudoDist_le_pseudoLength i hγ h0 h1).trans_eq hlen)
    (C.pseudoDist_nonneg i x y)

/-- Points connected by a $C^1$ curve $\gamma : [0, 1] \to M_i$ along which $\mathcal{N}_i$ is
constant lie in the same metric equivalence class. -/
theorem indistinguishable_of_contMDiffOn_tailMap_const (i : Fin (n + 1))
    {p q : C.manifold i} {γ : ℝ → C.manifold i}
    (hγ : ContMDiffOn 𝓘(ℝ) (eucModel (C.dim i)) 1 γ (Icc 0 1)) (h0 : γ 0 = p) (h1 : γ 1 = q)
    (hconst : ∀ s ∈ Icc (0 : ℝ) 1, C.tailMap i (γ s) = C.tailMap i p) :
    C.indistinguishable i p q :=
  C.indistinguishable_of_fiberPathEquiv i
    ⟨γ, TauCeti.Manifold.IsPiecewiseContMDiffOn.of_contMDiffOn zero_lt_one hγ, h0, h1, hconst⟩

/-- Canonical comparison map $M_i / {\sim_{\mathcal{N}_i}} \to M_i / {\sim_i}$. -/
def fiberPathToMetricQuotient (i : Fin (n + 1)) : C.FiberPathQuotient i → C.MetricQuotient i :=
  Quotient.lift (C.metricQuotientMk i) fun x y h ↦
    (C.metricQuotientMk_eq_iff i x y).mpr
      (C.indistinguishable_of_fiberPathEquiv i ((C.fiberPathEquivSetoid_rel i x y).mp h))
theorem fiberPathToMetricQuotient_def (i : Fin (n + 1)) :
    C.fiberPathToMetricQuotient i =
      Quotient.lift (C.metricQuotientMk i) fun x y h ↦
        (C.metricQuotientMk_eq_iff i x y).mpr
          (C.indistinguishable_of_fiberPathEquiv i ((C.fiberPathEquivSetoid_rel i x y).mp h)) := by
  rfl
@[simp] theorem fiberPathToMetricQuotient_mk (i : Fin (n + 1)) (x : C.manifold i) :
    C.fiberPathToMetricQuotient i (C.fiberPathQuotientMk i x) = C.metricQuotientMk i x := by rfl
theorem surjective_fiberPathToMetricQuotient (i : Fin (n + 1)) :
    Surjective (C.fiberPathToMetricQuotient i) := fun q ↦ by
  obtain ⟨x, rfl⟩ := C.surjective_metricQuotientMk i q
  exact ⟨C.fiberPathQuotientMk i x, C.fiberPathToMetricQuotient_mk i x⟩

/-- When $\mathcal{N}_i : M_i \to M_n$ is a smooth submersion with preconnected fibers, any two
points in the same fiber of $\mathcal{N}_i$ are joined by a piecewise $C^1$ curve inside the
fiber. -/
theorem fiberPathEquiv_of_tailMap_eq_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    {x y : C.manifold i} (hxy : C.tailMap i x = C.tailMap i y) :
    C.FiberPathEquiv i x y := by
  let a : C.manifold (Fin.last n) := C.tailMap i x
  let F : Set (C.manifold i) := C.tailMap i ⁻¹' {a}
  let dF := Module.finrank ℝ (EuclideanSpace ℝ (Fin (C.dim i))) -
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (C.dim (Fin.last n))))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (C.dim (Fin.last n)))) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (C.dim i))) :=
    LinearMap.finrank_le_finrank_of_surjective
      (f := (mfderiv (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n)))
        (C.tailMap i) x).toLinearMap) (hsub.surjective_mfderiv (by simp) x)
  have hreg : TauCeti.IsRegularValue (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n)))
      (C.tailMap i) a :=
    TauCeti.isRegularValue_iff.mpr fun z _ ↦
      TauCeti.isRegularPoint_iff.mpr (hsub.surjective_mfderiv (by simp) z)
  have hemb : Manifold.IsEmbeddedSubmanifold (eucModel (C.dim i)) ∞ dF F :=
    Manifold.isEmbeddedSubmanifold_preimage_regularValue (r := ∞) (by simp)
      (C.contMDiff_tailMap i) BoundarylessManifold.isInteriorPoint hreg hdim
  obtain ⟨CS, hman, hval⟩ := hemb.exists_inducedManifold
  let _ : ChartedSpace (Fin dF → ℝ) F := CS
  have _ : IsManifold 𝓘(ℝ, Fin dF → ℝ) ∞ F := hman
  have _ : ConnectedSpace F := Subtype.connectedSpace ⟨⟨x, rfl⟩, hconn a⟩
  obtain ⟨γF, hγF, h0, h1⟩ := Manifold.exists_isPiecewiseContMDiffOn_of_connectedSpace
    (I := 𝓘(ℝ, Fin dF → ℝ)) (⟨x, rfl⟩ : F) ⟨y, hxy.symm⟩
  exact ⟨Subtype.val ∘ γF,
    Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_comp_contMDiff hγF
      (hval.of_le (by simp)),
    congrArg Subtype.val h0, congrArg Subtype.val h1, fun s _ ↦ (γF s).2⟩

/-- When $\mathcal{N}_i : M_i \to M_n$ is a smooth submersion with preconnected fibers,
$x \sim_i y \iff x \sim_{\mathcal{N}_i} y$. -/
theorem indistinguishable_iff_fiberPathEquiv_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    (x y : C.manifold i) : C.indistinguishable i x y ↔ C.FiberPathEquiv i x y :=
  ⟨fun h ↦ C.fiberPathEquiv_of_tailMap_eq_of_isSubmersion i hsub hconn
    (C.tailMap_eq_of_indistinguishable i h), C.indistinguishable_of_fiberPathEquiv i⟩

/-- When $\mathcal{N}_i : M_i \to M_n$ is a smooth submersion with preconnected fibers,
$x \sim_i y \iff \mathcal{N}_i(x) = \mathcal{N}_i(y)$. -/
theorem indistinguishable_iff_tailMap_eq_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    (x y : C.manifold i) : C.indistinguishable i x y ↔ C.tailMap i x = C.tailMap i y :=
  ⟨C.tailMap_eq_of_indistinguishable i, fun h ↦ C.indistinguishable_of_fiberPathEquiv i
    (C.fiberPathEquiv_of_tailMap_eq_of_isSubmersion i hsub hconn h)⟩

/-- Bijectivity of $M_i / {\sim_{\mathcal{N}_i}} \to M_i / {\sim_i}$ when $\mathcal{N}_i$ is a
smooth submersion with preconnected fibers. -/
theorem bijective_fiberPathToMetricQuotient_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a})) :
    Bijective (C.fiberPathToMetricQuotient i) := by
  refine ⟨fun q₁ q₂ h ↦ ?_, C.surjective_fiberPathToMetricQuotient i⟩
  obtain ⟨x, rfl⟩ := C.surjective_fiberPathQuotientMk i q₁
  obtain ⟨y, rfl⟩ := C.surjective_fiberPathQuotientMk i q₂
  rw [C.fiberPathToMetricQuotient_mk, C.fiberPathToMetricQuotient_mk, C.metricQuotientMk_eq_iff,
    C.indistinguishable_iff_fiberPathEquiv_of_isSubmersion i hsub hconn] at h
  exact (C.fiberPathQuotientMk_eq_iff i x y).mpr h

/-- Canonical equivalence $M_i / {\sim_{\mathcal{N}_i}} \simeq M_i / {\sim_i}$ when
$\mathcal{N}_i$ is a smooth submersion with preconnected fibers. -/
def fiberPathQuotientEquivMetricQuotient_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a})) :
    C.FiberPathQuotient i ≃ C.MetricQuotient i :=
  Equiv.ofBijective (C.fiberPathToMetricQuotient i)
    (C.bijective_fiberPathToMetricQuotient_of_isSubmersion i hsub hconn)

@[simp] theorem fiberPathQuotientEquivMetricQuotient_of_isSubmersion_apply (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    (q : C.FiberPathQuotient i) :
    C.fiberPathQuotientEquivMetricQuotient_of_isSubmersion i hsub hconn q =
      C.fiberPathToMetricQuotient i q := by rfl

end ManifoldChain

end Papers.arxiv_2201_09656
