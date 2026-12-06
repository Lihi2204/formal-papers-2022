module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojun Dong, Fengyu Le, Meng Zhang,
   Si-Jing Tao, Chao Wang, Yong-Jian Han, Guo-Ping Guo, "Generalization to the Natural Gradient
   Descent", arXiv:2210.02764, https://arxiv.org/abs/2210.02764. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.PullbackNaturalGradient.Euclidean
public import PaperLib.Optimization.FirstOrder.PullbackNaturalGradient.RankDeficient
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Pullback Natural Gradient Descent for Classical Heisenberg Spin Models

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of Section 4.2 (Eqs. (24) and (25), `NG.tex:376-386`) of
Shaojun Dong, Fengyu Le, Meng Zhang, Si-Jing Tao, Chao Wang, Yong-Jian Han, and Guo-Ping Guo,
*Generalization to the Natural Gradient Descent* (`arXiv:2210.02764`):

- **Reference Normalization & Cost**: `spinRefMap`, `spinCost`, `spinRefCost` (summing over
  unordered edges `G.edgeFinset`, plus ordered-pair bridges `spinRefCost_eq_half_ordered` and
  `spinCost_eq_half_ordered`), factorization `spinCost_eq_spinRefCost`, and positive radial gauge
  invariance `spinCost_smul_pos`.
- **Flattened Coordinate Representation, Gradient & Quadratic Hessian**: `unflattenSpins`,
  `flattenSpins`, `spinRefMapFlat`, `spinHessianMatrix` (symmetry `isSymm_spinHessianMatrix`,
  quadratic-form identity `spinRefCost_eq_half_quadratic`, Fréchet gradient
  `hasGradientAt_spinRefCostFlat`, mixed second partial derivative
  `hasDerivAt_spinRefCost_second_partial`, and Euclidean Hessian bridge
  `hessianMatrix_spinRefCost`).
- **Site Jacobian & Radial Gauge Null Space**: `siteRadialVec`, `hasFDerivAt_spinRefMap_site`,
  `hasFDerivAt_spinRefMapFlat`, `coordJacobianMatrix_spinRefMapFlat_apply`,
  `coordJacobianMatrix_spinRefMapFlat_mulVec_siteRadial`,
  and `spinPullbackMetric_mulVec_siteRadial`.
- **Regularized Hessian Pullback Metric, Pseudoinverse Pushforward & Two-Spin Witnesses**:
  `spinPullbackMetric`, spectral lower bounds `neg_one_mul_dotProduct_le_spinHessianMatrix` and
  `neg_two_mul_dotProduct_le_spinHessianMatrix`, positive definiteness
  `posDef_regHessianMatrix_spinHessianMatrix_of_one_lt` (`1 < ε`) and
  `posDef_regHessianMatrix_spinHessianMatrix` (`2 < ε`), `spinPullbackMetric_pinv_pushforward`,
  `heisenberg_two_spin_witness`, and `heisenberg_two_spin_pullback_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_02764

open Filter Function Optimization.NaturalGradient Set
open scoped InnerProductSpace Matrix MatrixOrder RealInnerProductSpace Topology


private lemma inner_euclideanSpace_eq_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = ∑ i : Fin n, x i * y i := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

/-! ### Section 4.2: Classical Heisenberg Spin Model -/

section ClassicalHeisenbergSpin

/-- Reference normalization map sending each classical spin vector $\vec{S}_i \in \mathbb{R}^3$
to the unit-sphere reference variable $\vec{Y}_i = \vec{S}_i / \|\vec{S}_i\|$. -/
@[nolint defsWithUnderscore]
def spinRefMap {V : Type*} (S : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    EuclideanSpace ℝ (Fin 3) :=
  (‖S i‖⁻¹) • S i

/-- Definitional unfolding of `spinRefMap`. -/
theorem spinRefMap_def {V : Type*} (S : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    spinRefMap S i = (‖S i‖⁻¹) • S i := by rw [spinRefMap]

/-- Coordinatewise evaluation of `spinRefMap`. -/
@[simp, grind =]
theorem spinRefMap_apply {V : Type*} (S : V → EuclideanSpace ℝ (Fin 3)) (i : V) (α : Fin 3) :
    spinRefMap S i α = ‖S i‖⁻¹ * S i α := by rw [spinRefMap_def, PiLp.smul_apply, smul_eq_mul]

/-- If `S i = 0`, then `spinRefMap S i = 0`. -/
@[simp]
theorem spinRefMap_zero {V : Type*} (S : V → EuclideanSpace ℝ (Fin 3)) {i : V} (h : S i = 0) :
    spinRefMap S i = 0 := by simp [spinRefMap_def, h]

/-- Every nonzero classical spin vector is mapped by `spinRefMap` to a unit vector. -/
theorem spinRefMap_norm_eq_one {V : Type*} (S : V → EuclideanSpace ℝ (Fin 3))
    {i : V} (h : S i ≠ 0) : ‖spinRefMap S i‖ = 1 := by
  rw [spinRefMap_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- The reference spin vector always has norm at most `1`. -/
theorem spinRefMap_norm_le_one {V : Type*} (S : V → EuclideanSpace ℝ (Fin 3)) (i : V) :
    ‖spinRefMap S i‖ ≤ 1 := by
  if h : S i = 0 then simp [h] else rw [spinRefMap_norm_eq_one S h]

/-- Radial gauge invariance of `spinRefMap` under positive site-dependent rescalings. -/
theorem spinRefMap_smul_pos {V : Type*} (c : V → ℝ) (S : V → EuclideanSpace ℝ (Fin 3))
    {i : V} (hc : 0 < c i) : spinRefMap (fun i ↦ c i • S i) i = spinRefMap S i := by
  rw [spinRefMap_def, spinRefMap_def, norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul,
    show (c i)⁻¹ * ‖S i‖⁻¹ * c i = ‖S i‖⁻¹ by field_simp]

private lemma two_mul_sum_edgeFinset {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [Fintype G.edgeSet] (f : V → V → ℝ) (hf : ∀ i j, f i j = f j i) :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      ∑ i : V, ∑ j : V, if G.Adj i j then f i j else 0 := by
  let : DecidableEq V := Classical.decEq V
  let g : Sym2 V → ℝ := Sym2.lift ⟨f, hf⟩
  have h1 : ∑ d : G.Dart, g d.edge =
      ∑ e ∈ G.edgeFinset, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), g d.edge := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := G.edgeFinset) (g := SimpleGraph.Dart.edge)
      (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem) (fun d ↦ g d.edge)]
  have h2 : (∑ e ∈ G.edgeFinset,
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), g d.edge) =
      2 * ∑ e ∈ G.edgeFinset, g e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hconst : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), g d.edge =
        ((Finset.univ.filter (fun d : G.Dart ↦ d.edge = e)).card : ℝ) * g e := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    rw [hconst, G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he)]
    norm_num
  have h3 : ∑ d : G.Dart, g d.edge = ∑ i : V, ∑ j : V, if G.Adj i j then f i j else 0 := by
    have hbij : ∑ d : G.Dart, g d.edge =
        ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2), f p.1 p.2 := by
      refine Finset.sum_bij (fun d _ ↦ d.toProd)
        (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩)
        (fun d₁ _ d₂ _ h ↦ SimpleGraph.Dart.ext _ _ h)
        (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun d _ ↦ rfl)
    rw [hbij, Finset.sum_filter, Fintype.sum_prod_type]
  rw [← h2, ← h1, h3]

/-- Classical Heisenberg spin model cost function on an interaction graph `G` (Eq. (24)):
$L(\vec{S}) = \frac{1}{|V|} \sum_{\langle i, j \rangle}
\langle \vec{S}_i / \|\vec{S}_i\|, \vec{S}_j / \|\vec{S}_j\| \rangle$,
summing over unordered edges `e ∈ G.edgeFinset`. -/
@[nolint defsWithUnderscore]
def spinCost {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (S : V → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let : DecidableEq V := Classical.decEq V
  (1 / (Fintype.card V : ℝ)) *
    ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun i j ↦ inner ℝ (spinRefMap S i) (spinRefMap S j),
        fun _ _ ↦ real_inner_comm _ _⟩ e

/-- Definitional unfolding of `spinCost`. -/
theorem spinCost_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype G.edgeSet] (S : V → EuclideanSpace ℝ (Fin 3)) :
    spinCost G S = (1 / (Fintype.card V : ℝ)) *
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun i j ↦ inner ℝ (spinRefMap S i) (spinRefMap S j),
          fun _ _ ↦ real_inner_comm _ _⟩ e := by
  rw [spinCost]; congr 1
  refine Finset.sum_congr (Finset.ext fun e ↦ by simp) fun _ _ ↦ rfl

/-- Quadratic reference-space cost function for the classical Heisenberg spin model:
$\bar{L}(\vec{Y}) = \frac{1}{|V|} \sum_{\langle i, j \rangle} \langle \vec{Y}_i, \vec{Y}_j \rangle$,
summing over unordered edges `e ∈ G.edgeFinset`. -/
@[nolint defsWithUnderscore]
def spinRefCost {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (Y : V → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let : DecidableEq V := Classical.decEq V
  (1 / (Fintype.card V : ℝ)) *
    ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun i j ↦ inner ℝ (Y i) (Y j), fun _ _ ↦ real_inner_comm _ _⟩ e

/-- Definitional unfolding of `spinRefCost`. -/
theorem spinRefCost_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype G.edgeSet] (Y : V → EuclideanSpace ℝ (Fin 3)) :
    spinRefCost G Y = (1 / (Fintype.card V : ℝ)) *
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun i j ↦ inner ℝ (Y i) (Y j), fun _ _ ↦ real_inner_comm _ _⟩ e := by
  rw [spinRefCost]; congr 1
  refine Finset.sum_congr (Finset.ext fun e ↦ by simp) fun _ _ ↦ rfl

/-- Factorization `spinCost G S = spinRefCost G (spinRefMap S)`. -/
theorem spinCost_eq_spinRefCost {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (S : V → EuclideanSpace ℝ (Fin 3)) : spinCost G S = spinRefCost G (spinRefMap S) := by
  let : DecidableEq V := Classical.decEq V
  rw [spinCost_def, spinRefCost_def]

/-- Ordered-pair expansion of `spinRefCost`: summing over unordered edges equals half the sum
over ordered adjacent pairs `(i, j)`. -/
theorem spinRefCost_eq_half_ordered {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (Y : V → EuclideanSpace ℝ (Fin 3)) :
    spinRefCost G Y = (1 / 2 : ℝ) * ((1 / (Fintype.card V : ℝ)) *
      ∑ i : V, ∑ j : V, if G.Adj i j then inner ℝ (Y i) (Y j) else 0) := by
  let : DecidableEq V := Classical.decEq V
  rw [spinRefCost_def,
    ← two_mul_sum_edgeFinset G (fun i j ↦ inner ℝ (Y i) (Y j)) (fun _ _ ↦ real_inner_comm _ _)]
  ring

/-- Ordered-pair expansion of `spinCost`: summing over unordered edges equals half the sum
over ordered adjacent pairs `(i, j)`. -/
theorem spinCost_eq_half_ordered {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (S : V → EuclideanSpace ℝ (Fin 3)) :
    spinCost G S = (1 / 2 : ℝ) * ((1 / (Fintype.card V : ℝ)) * ∑ i : V, ∑ j : V,
      if G.Adj i j then inner ℝ (spinRefMap S i) (spinRefMap S j) else 0) := by
  rw [spinCost_eq_spinRefCost, spinRefCost_eq_half_ordered]

/-- Positive radial gauge invariance of the classical Heisenberg spin cost `spinCost`. -/
theorem spinCost_smul_pos {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (c : V → ℝ) (S : V → EuclideanSpace ℝ (Fin 3)) (hc : ∀ i, 0 < c i) :
    spinCost G (fun i ↦ c i • S i) = spinCost G S := by
  let : DecidableEq V := Classical.decEq V
  simp only [spinCost_def]; congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    simp only [Sym2.lift_mk]
    rw [spinRefMap_smul_pos c S (hc i), spinRefMap_smul_pos c S (hc j)]

/-- Unflattens a coordinate vector in `EuclideanSpace ℝ (Fin (n * 3))` into `n` classical spins in
`EuclideanSpace ℝ (Fin 3)` via `finProdFinEquiv`. -/
@[nolint defsWithUnderscore]
def unflattenSpins {n : ℕ} (x : EuclideanSpace ℝ (Fin (n * 3))) (i : Fin n) :
    EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun α ↦ x (finProdFinEquiv (i, α))

/-- Definitional unfolding of `unflattenSpins`. -/
theorem unflattenSpins_def {n : ℕ} (x : EuclideanSpace ℝ (Fin (n * 3))) (i : Fin n) :
    unflattenSpins x i = (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun α ↦ x (finProdFinEquiv (i, α)) := by
  rw [unflattenSpins]

/-- Coordinatewise evaluation of `unflattenSpins`. -/
@[simp, grind =]
theorem unflattenSpins_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin (n * 3))) (i : Fin n) (α : Fin 3) :
    unflattenSpins x i α = x (finProdFinEquiv (i, α)) := by
  rw [unflattenSpins_def]; rfl

/-- Flattens `n` classical spins in `EuclideanSpace ℝ (Fin 3)` into a single coordinate vector in
`EuclideanSpace ℝ (Fin (n * 3))` via `finProdFinEquiv.symm`. -/
@[nolint defsWithUnderscore]
def flattenSpins {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin (n * 3)) :=
  (WithLp.equiv 2 (Fin (n * 3) → ℝ)).symm fun k ↦
    Y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Definitional unfolding of `flattenSpins`. -/
theorem flattenSpins_def {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    flattenSpins Y = (WithLp.equiv 2 (Fin (n * 3) → ℝ)).symm fun k ↦
      Y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rw [flattenSpins]

/-- Coordinatewise evaluation of `flattenSpins`. -/
@[simp, grind =]
theorem flattenSpins_apply {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 3)) (k : Fin (n * 3)) :
    flattenSpins Y k = Y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rw [flattenSpins_def]; rfl

/-- `unflattenSpins` is a left inverse to `flattenSpins`. -/
@[simp]
theorem unflattenSpins_flattenSpins {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    unflattenSpins (flattenSpins Y) = Y := by ext i α; simp

/-- `flattenSpins` is a left inverse to `unflattenSpins`. -/
@[simp]
theorem flattenSpins_unflattenSpins {n : ℕ} (x : EuclideanSpace ℝ (Fin (n * 3))) :
    flattenSpins (unflattenSpins x) = x := by
  ext k; rw [flattenSpins_apply, unflattenSpins_apply, finProdFinEquiv.apply_symm_apply]

/-- Flattened spin reference map on `EuclideanSpace ℝ (Fin (n * 3))`, mapping `x` to
`flattenSpins (spinRefMap (unflattenSpins x))`. -/
@[nolint defsWithUnderscore]
def spinRefMapFlat {n : ℕ} (x : EuclideanSpace ℝ (Fin (n * 3))) : EuclideanSpace ℝ (Fin (n * 3)) :=
  flattenSpins (spinRefMap (unflattenSpins x))

/-- Definitional unfolding of `spinRefMapFlat`. -/
theorem spinRefMapFlat_def {n : ℕ} (x : EuclideanSpace ℝ (Fin (n * 3))) :
    spinRefMapFlat x = flattenSpins (spinRefMap (unflattenSpins x)) := by
  rw [spinRefMapFlat]

/-- Coordinatewise evaluation of `spinRefMapFlat`. -/
@[simp, grind =]
theorem spinRefMapFlat_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin (n * 3))) (k : Fin (n * 3)) :
    spinRefMapFlat x k =
      ‖unflattenSpins x (finProdFinEquiv.symm k).1‖⁻¹ * x k := by
  rw [spinRefMapFlat_def, flattenSpins_apply, spinRefMap_apply, unflattenSpins_apply,
    finProdFinEquiv.apply_symm_apply]

/-- Quadratic Hessian matrix of `spinRefCost G` on `Fin n × Fin 3` (indexed via
`finProdFinEquiv : Fin n × Fin 3 ≃ Fin (n * 3)`), with entry `1 / n` when `G.Adj i j` and
`α = β`, and `0` otherwise. -/
@[nolint defsWithUnderscore]
def spinHessianMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin (n * 3)) (Fin (n * 3)) ℝ :=
  Matrix.of fun a b ↦
    let p := finProdFinEquiv.symm a; let q := finProdFinEquiv.symm b
    if G.Adj p.1 q.1 ∧ p.2 = q.2 then (1 : ℝ) / n else 0

/-- Definitional unfolding of `spinHessianMatrix`. -/
theorem spinHessianMatrix_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    spinHessianMatrix G = Matrix.of fun a b ↦
      let p := finProdFinEquiv.symm a; let q := finProdFinEquiv.symm b
      if G.Adj p.1 q.1 ∧ p.2 = q.2 then (1 : ℝ) / n else 0 := by
  rw [spinHessianMatrix]

/-- Entrywise evaluation of `spinHessianMatrix`. -/
@[simp, grind =]
theorem spinHessianMatrix_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a b : Fin (n * 3)) : spinHessianMatrix G a b =
      if G.Adj (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 ∧
          (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2
      then (1 : ℝ) / n else 0 := by
  rw [spinHessianMatrix_def]; rfl

/-- Pair-indexed evaluation of `spinHessianMatrix` at `(i, α)` and `(j, β)`. -/
@[grind =]
theorem spinHessianMatrix_pair_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i j : Fin n) (α β : Fin 3) :
    spinHessianMatrix G (finProdFinEquiv (i, α)) (finProdFinEquiv (j, β)) =
      if G.Adj i j ∧ α = β then (1 : ℝ) / n else 0 := by simp [spinHessianMatrix_apply]

/-- Symmetry of `spinHessianMatrix G` via symmetry of `G.Adj`. -/
theorem isSymm_spinHessianMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (spinHessianMatrix G).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, spinHessianMatrix_apply,
    and_congr (G.adj_comm _ _) eq_comm]

/-- Quadratic-form identity showing `spinRefCost G (unflattenSpins y)` equals
`(1 / 2) * (y.ofLp ⬝ᵥ (spinHessianMatrix G *ᵥ y.ofLp))`. -/
theorem spinRefCost_eq_half_quadratic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (y : EuclideanSpace ℝ (Fin (n * 3))) :
    spinRefCost G (unflattenSpins y) =
      (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (spinHessianMatrix G *ᵥ y.ofLp)) := by
  have hquad : y.ofLp ⬝ᵥ (spinHessianMatrix G *ᵥ y.ofLp) = (1 : ℝ) / n * ∑ i : Fin n, ∑ j : Fin n,
        if G.Adj i j then inner ℝ (unflattenSpins y i) (unflattenSpins y j) else 0 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : G.Adj i j
    · simp only [hij, ↓reduceIte, inner_euclideanSpace_eq_sum, unflattenSpins_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_eq_single α]
      · simp [hij]; ring
      · intro β _ hβα; simp [hβα.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ α))
    · simp [hij]
  rw [hquad, spinRefCost_eq_half_ordered, Fintype.card_fin]

/-- Second directional derivative verification: the mixed second partial derivative of
`y ↦ spinRefCost G (unflattenSpins y)` along coordinate directions `a` and `b` equals
`spinHessianMatrix G a b`. -/
theorem hasDerivAt_spinRefCost_second_partial {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (y : EuclideanSpace ℝ (Fin (n * 3))) (a b : Fin (n * 3)) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun t : ℝ ↦
        spinRefCost G (unflattenSpins
          (y + s • EuclideanSpace.single a 1 + t • EuclideanSpace.single b 1))) 0)
      (spinHessianMatrix G a b) 0 := by
  let H := spinHessianMatrix G; have hH : Hᵀ = H := isSymm_spinHessianMatrix G
  let B : (Fin (n * 3) → ℝ) → (Fin (n * 3) → ℝ) → ℝ := fun u v ↦ u ⬝ᵥ (H *ᵥ v)
  have hB_symm : ∀ u v, B u v = B v u := fun u v ↦ by
    simp only [B, dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← Matrix.transpose_apply H j i, hH]; ring
  let ea : Fin (n * 3) → ℝ := (EuclideanSpace.single a (1 : ℝ)).ofLp
  let eb : Fin (n * 3) → ℝ := (EuclideanSpace.single b (1 : ℝ)).ofLp
  have hinner_eq : ∀ s : ℝ, deriv (fun t : ℝ ↦
      spinRefCost G (unflattenSpins
        (y + s • EuclideanSpace.single a 1 + t • EuclideanSpace.single b 1))) 0 =
      B y.ofLp eb + s * B ea eb := fun s ↦ by
    let c₀ := (1 / 2 : ℝ) * B y.ofLp y.ofLp + s * B y.ofLp ea + s ^ 2 * ((1 / 2 : ℝ) * B ea ea)
    let c₁ := B y.ofLp eb + s * B ea eb; let c₂ := (1 / 2 : ℝ) * B eb eb
    have hpoly : (fun t : ℝ ↦ spinRefCost G (unflattenSpins
        (y + s • EuclideanSpace.single a 1 + t • EuclideanSpace.single b 1))) =
        (fun _ : ℝ ↦ c₀) + (fun t : ℝ ↦ id t * c₁) + (fun t : ℝ ↦ t ^ 2 * c₂) := by
      funext t; rw [spinRefCost_eq_half_quadratic]
      change (1 / 2 : ℝ) * B ((y.ofLp + s • ea) + t • eb) ((y.ofLp + s • ea) + t • eb) = _
      simp only [B, add_dotProduct, Matrix.mulVec_add, dotProduct_add, smul_dotProduct,
        Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have h1 : ea ⬝ᵥ (H *ᵥ y.ofLp) = y.ofLp ⬝ᵥ (H *ᵥ ea) := hB_symm ea y.ofLp
      have h2 : eb ⬝ᵥ (H *ᵥ y.ofLp) = y.ofLp ⬝ᵥ (H *ᵥ eb) := hB_symm eb y.ofLp
      have h3 : eb ⬝ᵥ (H *ᵥ ea) = ea ⬝ᵥ (H *ᵥ eb) := hB_symm eb ea
      dsimp only [B, c₀, c₁, c₂] at *; rw [h1, h2, h3]; simp only [Pi.add_apply, id_eq]; ring
    have hd0 := ((hasDerivAt_const (0 : ℝ) c₀).add
      ((hasDerivAt_id (0 : ℝ)).mul_const c₁)).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂)
    rw [hpoly, hd0.deriv]; simp [c₁]
  simp_rw [hinner_eq]
  have hab : B ea eb = spinHessianMatrix G a b := by
    dsimp only [B, ea, eb, H]
    simp only [EuclideanSpace.single, dotProduct, Matrix.mulVec, PiLp.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, one_mul,
      zero_mul]
  rw [← hab, show (fun s : ℝ ↦ B y.ofLp eb + s * B ea eb) =
      (fun _ : ℝ ↦ B y.ofLp eb) + (fun s : ℝ ↦ id s * B ea eb) from funext fun s ↦ by simp]
  simpa using
    (hasDerivAt_const (0 : ℝ) (B y.ofLp eb)).add ((hasDerivAt_id (0 : ℝ)).mul_const (B ea eb))

/-- Regularized Hessian pullback metric `G^{spin}(x) = J(x)^T (H_{spin} + ε I) J(x)`. -/
@[nolint defsWithUnderscore]
def spinPullbackMetric {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n * 3))) : Matrix (Fin (n * 3)) (Fin (n * 3)) ℝ :=
  pullbackMetricMatrix (coordJacobianMatrix spinRefMapFlat x)
    (regHessianMatrix (spinHessianMatrix G) ε)

/-- Definitional unfolding of `spinPullbackMetric`. -/
theorem spinPullbackMetric_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n * 3))) : spinPullbackMetric G ε x =
      pullbackMetricMatrix (coordJacobianMatrix spinRefMapFlat x)
        (regHessianMatrix (spinHessianMatrix G) ε) := by
  rw [spinPullbackMetric]

/-- Symmetry of `spinPullbackMetric G ε x` for every graph `G`, shift `ε`, and configuration `x`. -/
theorem isSymm_spinPullbackMetric {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n * 3))) : (spinPullbackMetric G ε x).IsSymm :=
  isSymm_pullbackMetricMatrix _ (isSymm_regHessianMatrix (isSymm_spinHessianMatrix G) ε)

/-- Positive semidefiniteness of `spinPullbackMetric G ε x` whenever
`regHessianMatrix (spinHessianMatrix G) ε` is positive definite. -/
theorem posSemidef_spinPullbackMetric {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε : ℝ} (hpos : (regHessianMatrix (spinHessianMatrix G) ε).PosDef)
    (x : EuclideanSpace ℝ (Fin (n * 3))) : (spinPullbackMetric G ε x).PosSemidef :=
  posSemidef_pullbackMetricMatrix _ hpos.posSemidef

/-- Sharp uniform Rayleigh lower bound `-1 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (spinHessianMatrix G *ᵥ v)` for any
interaction graph `G` on `Fin n`. -/
theorem neg_one_mul_dotProduct_le_spinHessianMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin (n * 3) → ℝ) :
    (-1 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (spinHessianMatrix G *ᵥ v) := by
  by_cases hn : n = 0
  · subst hn; simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let w : Fin n → Fin 3 → ℝ := fun i α ↦ v (finProdFinEquiv (i, α))
  have hv_norm : v ⬝ᵥ v = ∑ α : Fin 3, ∑ i : Fin n, w i α ^ 2 := by
    simp only [dotProduct]; rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; simp [w, sq]
  have hquad : v ⬝ᵥ (spinHessianMatrix G *ᵥ v) =
      (1 : ℝ) / n * ∑ α : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
        if G.Adj i j then w i α * w j α else 0 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin 3)))]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single α]
    · by_cases hij : G.Adj i j
      · simp [hij, w]; ring
      · simp [hij]
    · intro β _ hβα; rw [spinHessianMatrix_pair_apply]; simp [hβα.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ α))
  have hper_alpha : ∀ α : Fin 3, -(n : ℝ) * ∑ i : Fin n, w i α ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then w i α * w j α else 0 := fun α ↦ by
    have hpt : ∀ i j : Fin n, -(1 / 2 : ℝ) * (w i α ^ 2 + w j α ^ 2) ≤
        if G.Adj i j then w i α * w j α else 0 := fun i j ↦ by
      split_ifs <;> nlinarith [sq_nonneg (w i α + w j α), sq_nonneg (w i α), sq_nonneg (w j α)]
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpt i j
    have hinner : ∀ i : Fin n, (∑ j : Fin n, -(1 / 2 : ℝ) * (w i α ^ 2 + w j α ^ 2)) =
        -(1 / 2 : ℝ) * ((n : ℝ) * w i α ^ 2 + ∑ j : Fin n, w j α ^ 2) := fun i ↦ by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hsum_eval : (∑ i : Fin n, ∑ j : Fin n, -(1 / 2 : ℝ) * (w i α ^ 2 + w j α ^ 2)) =
        -(n : ℝ) * ∑ i : Fin n, w i α ^ 2 := by
      simp_rw [hinner]; rw [← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum Finset.univ (fun i ↦ w i α ^ 2) (n : ℝ),
        Finset.sum_const (s := Finset.univ), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  rw [hv_norm, hquad]
  have hsum_alpha : -(n : ℝ) * ∑ α : Fin 3, ∑ i : Fin n, w i α ^ 2 ≤
      ∑ α : Fin 3, ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then w i α * w j α else 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun α _ ↦ hper_alpha α
  have hmul := mul_le_mul_of_nonneg_left hsum_alpha (by positivity : (0 : ℝ) ≤ 1 / n)
  calc (-1 : ℝ) * ∑ α : Fin 3, ∑ i : Fin n, w i α ^ 2
      = (1 : ℝ) / n * (-(n : ℝ) * ∑ α : Fin 3, ∑ i : Fin n, w i α ^ 2) := by field_simp
    _ ≤ (1 : ℝ) / n * ∑ α : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
          if G.Adj i j then w i α * w j α else 0 := hmul

/-- Uniform Rayleigh lower bound `-2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (spinHessianMatrix G *ᵥ v)` for any
interaction graph `G` on `Fin n` (corollary of `neg_one_mul_dotProduct_le_spinHessianMatrix`). -/
theorem neg_two_mul_dotProduct_le_spinHessianMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin (n * 3) → ℝ) :
    (-2 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (spinHessianMatrix G *ᵥ v) := by
  have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  linarith [neg_one_mul_dotProduct_le_spinHessianMatrix G v]

/-- For any interaction graph `G` on `Fin n` and regularization parameter `1 < ε`,
`regHessianMatrix (spinHessianMatrix G) ε` is positive definite. -/
theorem posDef_regHessianMatrix_spinHessianMatrix_of_one_lt {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {ε : ℝ} (hε : 1 < ε) :
    (regHessianMatrix (spinHessianMatrix G) ε).PosDef :=
  posDef_regHessianMatrix_of_lower_bound (isSymm_spinHessianMatrix G)
    (neg_one_mul_dotProduct_le_spinHessianMatrix G) (by linarith)

/-- For any interaction graph `G` on `Fin n` and regularization parameter `2 < ε`,
`regHessianMatrix (spinHessianMatrix G) ε` is positive definite. -/
theorem posDef_regHessianMatrix_spinHessianMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {ε : ℝ} (hε : 2 < ε) :
    (regHessianMatrix (spinHessianMatrix G) ε).PosDef :=
  posDef_regHessianMatrix_spinHessianMatrix_of_one_lt G (by linarith)

/-- Two-spin complete graph `⊤` witness: `S 0 = (1, 0, 0)`, `S 1 = (-1, 0, 0)` achieves global
minimum `spinCost = -1 / 2`, with `PosDef` regularized Hessian and `PosSemidef` pullback metric at
`ε = 3`. -/
theorem heisenberg_two_spin_witness : let G : SimpleGraph (Fin 2) := ⊤
    let S₀ : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦
      if i = 0 then EuclideanSpace.single 0 (1 : ℝ) else EuclideanSpace.single 0 (-1 : ℝ)
    spinRefMap S₀ 0 = EuclideanSpace.single 0 (1 : ℝ) ∧
      spinRefMap S₀ 1 = EuclideanSpace.single 0 (-1 : ℝ) ∧
      spinCost G S₀ = -1 / 2 ∧
      (∀ S : Fin 2 → EuclideanSpace ℝ (Fin 3), -1 / 2 ≤ spinCost G S) ∧
      (regHessianMatrix (spinHessianMatrix G) 3).PosDef ∧
      (spinPullbackMetric G 3 (flattenSpins S₀)).IsSymm ∧
      (spinPullbackMetric G 3 (flattenSpins S₀)).PosSemidef := by
  intro G S₀
  have hY0 : spinRefMap S₀ 0 = EuclideanSpace.single 0 (1 : ℝ) := by
    simp [spinRefMap_def, S₀, EuclideanSpace.single]
  have hY1 : spinRefMap S₀ 1 = EuclideanSpace.single 0 (-1 : ℝ) := by
    simp [spinRefMap_def, S₀, EuclideanSpace.single]
  have h00 : ¬ G.Adj 0 0 := G.loopless.irrefl 0; have h11 : ¬ G.Adj 1 1 := G.loopless.irrefl 1
  have h01 : G.Adj 0 1 := by decide
  have h10 : G.Adj 1 0 := by decide
  have hcost_val : spinCost G S₀ = -1 / 2 := by
    rw [spinCost_eq_half_ordered, Fintype.card_fin, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [h00, h11, h01, h10, ↓reduceIte, hY0, hY1, inner_euclideanSpace_eq_sum,
      Fin.sum_univ_three, EuclideanSpace.single, PiLp.single_apply]; norm_num
  have hcost_min : ∀ S : Fin 2 → EuclideanSpace ℝ (Fin 3), -1 / 2 ≤ spinCost G S := by
    intro S
    rw [spinCost_eq_half_ordered, Fintype.card_fin, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [h00, h11, h01, h10, ↓reduceIte]
    have hcs := abs_real_inner_le_norm (spinRefMap S 0) (spinRefMap S 1)
    have hle1 : ‖spinRefMap S 0‖ * ‖spinRefMap S 1‖ ≤ 1 := by
      nlinarith [spinRefMap_norm_le_one S 0, spinRefMap_norm_le_one S 1,
        norm_nonneg (spinRefMap S 0), norm_nonneg (spinRefMap S 1)]
    have hlow : -1 ≤ inner ℝ (spinRefMap S 0) (spinRefMap S 1) := (abs_le.mp (hcs.trans hle1)).1
    have hsym : inner ℝ (spinRefMap S 1) (spinRefMap S 0) =
        inner ℝ (spinRefMap S 0) (spinRefMap S 1) := real_inner_comm _ _
    linarith
  exact ⟨hY0, hY1, hcost_val, hcost_min, posDef_regHessianMatrix_spinHessianMatrix G (by norm_num),
    isSymm_spinPullbackMetric G 3 (flattenSpins S₀), posSemidef_spinPullbackMetric G
      (posDef_regHessianMatrix_spinHessianMatrix G (by norm_num)) (flattenSpins S₀)⟩

private lemma inner_toEuclideanLin_eq_dotProduct {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanLin H y) = x.ofLp ⬝ᵥ (H *ᵥ y.ofLp) := by
  rw [inner_euclideanSpace_eq_sum]
  rfl

private lemma inner_toEuclideanLin_symm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanLin H y) = inner ℝ (Matrix.toEuclideanLin H x) y := by
  rw [inner_toEuclideanLin_eq_dotProduct, real_inner_comm, inner_toEuclideanLin_eq_dotProduct,
    Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hH, dotProduct_comm]

private lemma norm_sq_euclideanSpace_eq_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanSpace_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm

/-- Exact Fréchet gradient of the flattened quadratic reference cost
`z ↦ spinRefCost G (unflattenSpins z)`:
`HasGradientAt (fun z ↦ spinRefCost G (unflattenSpins z))`
`(Matrix.toEuclideanLin (spinHessianMatrix G) y) y`. -/
theorem hasGradientAt_spinRefCostFlat {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (y : EuclideanSpace ℝ (Fin (n * 3))) :
    HasGradientAt (fun z ↦ spinRefCost G (unflattenSpins z))
      (Matrix.toEuclideanLin (spinHessianMatrix G) y) y := by
  let T : EuclideanSpace ℝ (Fin (n * 3)) →L[ℝ] EuclideanSpace ℝ (Fin (n * 3)) :=
    (Matrix.toEuclideanLin (spinHessianMatrix G)).toContinuousLinearMap
  have hQ : (fun z ↦ spinRefCost G (unflattenSpins z)) = fun z ↦ (1 / 2 : ℝ) * inner ℝ z (T z) :=
    funext fun z ↦ by
      rw [spinRefCost_eq_half_quadratic]
      change (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (spinHessianMatrix G *ᵥ z.ofLp)) =
        (1 / 2 : ℝ) * inner ℝ z (Matrix.toEuclideanLin (spinHessianMatrix G) z)
      rw [inner_toEuclideanLin_eq_dotProduct]
  rw [hasGradientAt_iff_hasFDerivAt, hQ]
  refine (((hasFDerivAt_id y).inner ℝ T.hasFDerivAt).const_smul (1 / 2 : ℝ)).congr_fderiv ?_
  ext h
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply, smul_eq_mul]
  have hsym : inner ℝ y (T h) = inner ℝ (T y) h :=
    inner_toEuclideanLin_symm (isSymm_spinHessianMatrix G) y h
  change (1 / 2 : ℝ) * (inner ℝ y (T h) + inner ℝ h (T y)) = inner ℝ (T y) h
  rw [hsym, real_inner_comm h (T y)]
  ring

/-- Exact Euclidean Hessian matrix of the flattened quadratic reference cost
`z ↦ spinRefCost G (unflattenSpins z)`:
`Optimization.hessianMatrix (fun z ↦ spinRefCost G (unflattenSpins z)) y = spinHessianMatrix G`.
-/
theorem hessianMatrix_spinRefCost {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (y : EuclideanSpace ℝ (Fin (n * 3))) :
    Optimization.hessianMatrix (fun z ↦ spinRefCost G (unflattenSpins z)) y =
      spinHessianMatrix G := by
  let φ : EuclideanSpace ℝ (Fin (n * 3)) → ℝ := fun z ↦ spinRefCost G (unflattenSpins z)
  let T : EuclideanSpace ℝ (Fin (n * 3)) →L[ℝ] EuclideanSpace ℝ (Fin (n * 3)) :=
    (Matrix.toEuclideanLin (spinHessianMatrix G)).toContinuousLinearMap
  have hgrad : gradient φ = T := funext fun z ↦ (hasGradientAt_spinRefCostFlat G z).gradient
  have hfderiv : fderiv ℝ φ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n * 3)))).toContinuousLinearMap ∘
        T := by
    funext z
    rw [(hasGradientAt_spinRefCostFlat G z).hasFDerivAt.fderiv]
    ext h
    simp [T]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) y := by
    rw [hfderiv]
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin (n * 3)))).toContinuousLinearMap.comp T).differentiableAt
  ext j k
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff j k, hgrad, T.hasFDerivAt.fderiv]
  change (spinHessianMatrix G *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) k =
    spinHessianMatrix G j k
  have hj : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j (1 : ℝ) := rfl
  rw [hj, Matrix.mulVec_single_one]
  change spinHessianMatrix G k j = spinHessianMatrix G j k
  rw [← Matrix.transpose_apply (spinHessianMatrix G) j k, isSymm_spinHessianMatrix G]

/-- Radial gauge tangent vector at site `i`: agrees with `x` on the `i`-th spin block
`(i, α)` (`α : Fin 3`) and vanishes on all other sites. -/
@[nolint defsWithUnderscore]
def siteRadialVec {n : ℕ} (x : EuclideanSpace ℝ (Fin (n * 3))) (i : Fin n) :
    Fin (n * 3) → ℝ :=
  fun k ↦ if (finProdFinEquiv.symm k).1 = i then x k else 0

/-- Definitional unfolding of `siteRadialVec`. -/
theorem siteRadialVec_def {n : ℕ} (x : EuclideanSpace ℝ (Fin (n * 3))) (i : Fin n) :
    siteRadialVec x i = fun k ↦ if (finProdFinEquiv.symm k).1 = i then x k else 0 := by
  funext k; rw [siteRadialVec]

/-- Coordinatewise evaluation of `siteRadialVec`. -/
@[simp, grind =]
theorem siteRadialVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin (n * 3))) (i : Fin n)
    (k : Fin (n * 3)) :
    siteRadialVec x i k = if (finProdFinEquiv.symm k).1 = i then x k else 0 := by
  rw [siteRadialVec_def]

/-- Pair-indexed evaluation of `siteRadialVec` at `(j, α)`. -/
@[grind =]
theorem siteRadialVec_pair_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin (n * 3))) (i j : Fin n)
    (α : Fin 3) :
    siteRadialVec x i (finProdFinEquiv (j, α)) =
      if j = i then unflattenSpins x i α else 0 := by
  rw [siteRadialVec_apply, finProdFinEquiv.symm_apply_apply]
  split_ifs with hji
  · subst hji; rw [unflattenSpins_apply]
  · rfl

private lemma hasFDerivAt_normalize {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ (‖u‖⁻¹) • u)
      ((‖y‖⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        ((‖y‖ ^ 3)⁻¹) • (innerSL ℝ y).smulRight y) y := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hnorm_raw :=
    (Real.hasDerivAt_sqrt (pow_ne_zero 2 hn)).comp_hasFDerivAt y (hasFDerivAt_id y).norm_sq
  rw [show (Real.sqrt ∘ fun u : EuclideanSpace ℝ (Fin d) ↦ ‖id u‖ ^ 2) = norm from
    funext fun u ↦ Real.sqrt_sq (norm_nonneg u)] at hnorm_raw
  have hnorm : HasFDerivAt (norm : EuclideanSpace ℝ (Fin d) → ℝ) ((‖y‖⁻¹) • innerSL ℝ y) y := by
    refine hnorm_raw.congr_fderiv ?_; ext v
    simp only [id_eq, Real.sqrt_sq (norm_nonneg y), smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_id', smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
    field_simp
  have hinv : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖⁻¹)
      ((-(‖y‖ ^ 3)⁻¹) • innerSL ℝ y) y := by
    refine ((hasDerivAt_inv hn).comp_hasFDerivAt y hnorm).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
  refine (hinv.smul (hasFDerivAt_id y)).congr_fderiv ?_; ext v α
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_id', id_eq, innerSL_apply_apply, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]; ring

/-- Fréchet derivative of the `i`-th site reference spin map
`z ↦ spinRefMap (unflattenSpins z) i` at any configuration `x` with `unflattenSpins x i ≠ 0`. -/
theorem hasFDerivAt_spinRefMap_site {n : ℕ} {x : EuclideanSpace ℝ (Fin (n * 3))} (i : Fin n)
    (hxi : unflattenSpins x i ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n * 3)) ↦ spinRefMap (unflattenSpins z) i)
      (((‖unflattenSpins x i‖⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
          ((‖unflattenSpins x i‖ ^ 3)⁻¹) •
            (innerSL ℝ (unflattenSpins x i)).smulRight (unflattenSpins x i)).comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun α ↦
            (EuclideanSpace.proj (finProdFinEquiv (i, α)) :
              EuclideanSpace ℝ (Fin (n * 3)) →L[ℝ] ℝ))))
      x := by
  let P : EuclideanSpace ℝ (Fin (n * 3)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun α ↦
        (EuclideanSpace.proj (finProdFinEquiv (i, α)) :
          EuclideanSpace ℝ (Fin (n * 3)) →L[ℝ] ℝ))
  have hP_eq : (fun z : EuclideanSpace ℝ (Fin (n * 3)) ↦ unflattenSpins z i) = P := by
    funext z; ext α
    simp [P, unflattenSpins_apply]
  have hcomp :
      (fun z : EuclideanSpace ℝ (Fin (n * 3)) ↦ spinRefMap (unflattenSpins z) i) =
        (fun u : EuclideanSpace ℝ (Fin 3) ↦ (‖u‖⁻¹) • u) ∘ P := by
    funext z
    rw [spinRefMap_def, Function.comp_apply, ← hP_eq]
  rw [hcomp]
  have hPx : P x = unflattenSpins x i := by rw [← hP_eq]
  have hd := (hasFDerivAt_normalize (y := P x) (by rwa [hPx])).comp x P.hasFDerivAt
  rwa [hPx] at hd

/-- Fréchet derivative of the flattened reference spin map `spinRefMapFlat` at any configuration
`x` with all spins nonzero (`∀ i : Fin n, unflattenSpins x i ≠ 0`). -/
theorem hasFDerivAt_spinRefMapFlat {n : ℕ} {x : EuclideanSpace ℝ (Fin (n * 3))}
    (hx : ∀ i : Fin n, unflattenSpins x i ≠ 0) :
    HasFDerivAt (spinRefMapFlat (n := n))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n * 3) ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦
          (EuclideanSpace.proj (finProdFinEquiv.symm k).2 :
              EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
            (((‖unflattenSpins x (finProdFinEquiv.symm k).1‖⁻¹) •
                  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
                ((‖unflattenSpins x (finProdFinEquiv.symm k).1‖ ^ 3)⁻¹) •
                  (innerSL ℝ (unflattenSpins x (finProdFinEquiv.symm k).1)).smulRight
                    (unflattenSpins x (finProdFinEquiv.symm k).1)).comp
              ((PiLp.continuousLinearEquiv 2 ℝ
                    (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
                (ContinuousLinearMap.pi fun α ↦
                  (EuclideanSpace.proj (finProdFinEquiv ((finProdFinEquiv.symm k).1, α)) :
                    EuclideanSpace ℝ (Fin (n * 3)) →L[ℝ] ℝ))))))
      x := by
  have hcoord : ∀ k : Fin (n * 3), HasFDerivAt (fun z ↦ spinRefMapFlat z k)
      ((EuclideanSpace.proj (finProdFinEquiv.symm k).2 :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
        (((‖unflattenSpins x (finProdFinEquiv.symm k).1‖⁻¹) •
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
            ((‖unflattenSpins x (finProdFinEquiv.symm k).1‖ ^ 3)⁻¹) •
              (innerSL ℝ (unflattenSpins x (finProdFinEquiv.symm k).1)).smulRight
                (unflattenSpins x (finProdFinEquiv.symm k).1)).comp
          ((PiLp.continuousLinearEquiv 2 ℝ
                (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun α ↦
              (EuclideanSpace.proj (finProdFinEquiv ((finProdFinEquiv.symm k).1, α)) :
                EuclideanSpace ℝ (Fin (n * 3)) →L[ℝ] ℝ)))))
      x := fun k ↦ by
    have hfun : (fun z : EuclideanSpace ℝ (Fin (n * 3)) ↦ spinRefMapFlat z k) =
        fun z ↦ (EuclideanSpace.proj (finProdFinEquiv.symm k).2 :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (spinRefMap (unflattenSpins z)
            (finProdFinEquiv.symm k).1) := by
      funext z; rw [spinRefMapFlat_def, flattenSpins_apply]; rfl
    rw [hfun]
    exact (EuclideanSpace.proj (finProdFinEquiv.symm k).2 :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp x
        (hasFDerivAt_spinRefMap_site (finProdFinEquiv.symm k).1
          (hx (finProdFinEquiv.symm k).1))
  have hflat : (spinRefMapFlat (n := n)) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n * 3) ↦ ℝ)).symm.toContinuousLinearMap ∘
        fun z k ↦ spinRefMapFlat z k := by
    funext z; ext k; simp [PiLp.coe_symm_continuousLinearEquiv]
  rw [hflat]
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (n * 3) ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp x
      (hasFDerivAt_pi.2 hcoord)

private lemma coordJacobianMatrix_spinRefMapFlat_site_apply {n : ℕ}
    {x : EuclideanSpace ℝ (Fin (n * 3))} {a : Fin (n * 3)}
    (hxa : unflattenSpins x (finProdFinEquiv.symm a).1 ≠ 0) (b : Fin (n * 3)) :
    coordJacobianMatrix spinRefMapFlat x a b =
      if (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 then
        (if (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 then
          ‖unflattenSpins x (finProdFinEquiv.symm a).1‖⁻¹ else 0) -
          unflattenSpins x (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 *
            unflattenSpins x (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).2 /
              ‖unflattenSpins x (finProdFinEquiv.symm a).1‖ ^ 3
      else 0 := by
  let i := (finProdFinEquiv.symm a).1
  let α := (finProdFinEquiv.symm a).2
  let j := (finProdFinEquiv.symm b).1
  let β := (finProdFinEquiv.symm b).2
  have hfun : (fun z : EuclideanSpace ℝ (Fin (n * 3)) ↦ spinRefMapFlat z a) =
      fun z ↦ (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (spinRefMap (unflattenSpins z) i) := by
    funext z; rw [spinRefMapFlat_def, flattenSpins_apply]; rfl
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n * 3)) ↦ spinRefMapFlat z a)
      ((EuclideanSpace.proj α : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
        (((‖unflattenSpins x i‖⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
            ((‖unflattenSpins x i‖ ^ 3)⁻¹) •
              (innerSL ℝ (unflattenSpins x i)).smulRight (unflattenSpins x i)).comp
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun γ ↦
              (EuclideanSpace.proj (finProdFinEquiv (i, γ)) :
                EuclideanSpace ℝ (Fin (n * 3)) →L[ℝ] ℝ))))) x := by
    rw [hfun]
    exact (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp x
      (hasFDerivAt_spinRefMap_site i hxa)
  rw [coordJacobianMatrix_apply, hproj.fderiv]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq,
    innerSL_apply_apply, EuclideanSpace.coe_proj, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  let w : EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
      ((ContinuousLinearMap.pi fun γ ↦
        (EuclideanSpace.proj (finProdFinEquiv (i, γ)) : EuclideanSpace ℝ (Fin (n * 3)) →L[ℝ] ℝ))
          (EuclideanSpace.single b (1 : ℝ)))
  have hw : w = if i = j then EuclideanSpace.single β (1 : ℝ) else 0 := by
    ext γ
    have hwγ : w γ = (EuclideanSpace.single b (1 : ℝ)) (finProdFinEquiv (i, γ)) := rfl
    rw [hwγ]
    simp only [EuclideanSpace.single, PiLp.single_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, PiLp.single_apply]
      have hiff : finProdFinEquiv (j, γ) = b ↔ γ = β := by
        have hb : b = finProdFinEquiv (j, β) := (finProdFinEquiv.apply_symm_apply b).symm
        rw [hb, finProdFinEquiv.apply_eq_iff_eq]
        exact ⟨fun h ↦ (Prod.ext_iff.mp h).2, fun h ↦ Prod.ext rfl h⟩
      simp only [hiff]
    · simp only [hij, ↓reduceIte, PiLp.zero_apply]
      have hne : finProdFinEquiv (i, γ) ≠ b := by
        intro heq
        have := congrArg (fun k ↦ (finProdFinEquiv.symm k).1) heq
        simp only [finProdFinEquiv.symm_apply_apply] at this
        exact hij this
      simp [hne]
  change ‖unflattenSpins x i‖⁻¹ * w α -
      (‖unflattenSpins x i‖ ^ 3)⁻¹ * (inner ℝ (unflattenSpins x i) w * unflattenSpins x i α) =
    if i = j then
      (if α = β then ‖unflattenSpins x i‖⁻¹ else 0) -
        unflattenSpins x i α * unflattenSpins x i β / ‖unflattenSpins x i‖ ^ 3
    else 0
  rw [hw]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, EuclideanSpace.inner_single_right, RCLike.conj_to_real,
      EuclideanSpace.single, PiLp.single_apply]
    split_ifs <;> simp <;> ring
  · simp [hij]

/-- Block-diagonal entrywise formula for `coordJacobianMatrix spinRefMapFlat x` when all site
spins are nonzero (`∀ i : Fin n, unflattenSpins x i ≠ 0`): the `(i, α), (j, β)` block vanishes
for `i ≠ j` and equals `δ_{αβ} / ‖S_i‖ - S_{i,α} S_{i,β} / ‖S_i‖^3` when `i = j`. -/
theorem coordJacobianMatrix_spinRefMapFlat_apply {n : ℕ}
    {x : EuclideanSpace ℝ (Fin (n * 3))} (hx : ∀ i : Fin n, unflattenSpins x i ≠ 0)
    (a b : Fin (n * 3)) :
    coordJacobianMatrix spinRefMapFlat x a b =
      if (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 then
        (if (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 then
          ‖unflattenSpins x (finProdFinEquiv.symm a).1‖⁻¹ else 0) -
          unflattenSpins x (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 *
            unflattenSpins x (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).2 /
              ‖unflattenSpins x (finProdFinEquiv.symm a).1‖ ^ 3
      else 0 :=
  coordJacobianMatrix_spinRefMapFlat_site_apply (hx _) b

/-- Pair-indexed evaluation of `coordJacobianMatrix spinRefMapFlat x` when all site spins are
nonzero. -/
@[grind =]
theorem coordJacobianMatrix_spinRefMapFlat_pair_apply {n : ℕ}
    {x : EuclideanSpace ℝ (Fin (n * 3))} (hx : ∀ i : Fin n, unflattenSpins x i ≠ 0)
    (i j : Fin n) (α β : Fin 3) :
    coordJacobianMatrix spinRefMapFlat x (finProdFinEquiv (i, α)) (finProdFinEquiv (j, β)) =
      if i = j then
        (if α = β then ‖unflattenSpins x i‖⁻¹ else 0) -
          unflattenSpins x i α * unflattenSpins x i β / ‖unflattenSpins x i‖ ^ 3
      else 0 := by
  simpa using coordJacobianMatrix_spinRefMapFlat_apply hx
    (finProdFinEquiv (i, α)) (finProdFinEquiv (j, β))

private lemma coordJacobianMatrix_spinRefMapFlat_zero_site {n : ℕ}
    {x : EuclideanSpace ℝ (Fin (n * 3))} {a : Fin (n * 3)}
    (hxa : unflattenSpins x (finProdFinEquiv.symm a).1 = 0) (b : Fin (n * 3)) :
    coordJacobianMatrix spinRefMapFlat x a b = 0 := by
  let j := (finProdFinEquiv.symm a).1
  let α := (finProdFinEquiv.symm a).2
  let f : EuclideanSpace ℝ (Fin (n * 3)) → ℝ := fun z ↦ spinRefMapFlat z a
  have hnot : ¬ DifferentiableAt ℝ f x := by
    intro hdiff
    let γ : ℝ → EuclideanSpace ℝ (Fin (n * 3)) := fun t ↦ x + t • EuclideanSpace.single a 1
    have hγ_cont : ContinuousAt γ 0 :=
      ContinuousAt.add continuousAt_const (ContinuousAt.smul continuousAt_id continuousAt_const)
    have h0 : γ 0 = x := by simp [γ]
    have hγ_tend : Tendsto (fun t ↦ f (γ t)) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
      have h1 : Tendsto (f ∘ γ) (𝓝 (0 : ℝ)) (𝓝 (f (γ 0))) :=
        (hdiff.continuousAt.comp_of_eq hγ_cont h0).tendsto
      rw [h0] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hfx : f x = 0 := by
      dsimp only [f]
      rw [spinRefMapFlat_apply]
      change ‖unflattenSpins x j‖⁻¹ * x a = 0
      rw [hxa, norm_zero, inv_zero, zero_mul]
    have hγ_val : ∀ t ∈ Ioi (0 : ℝ), f (γ t) = 1 := fun t (ht : 0 < t) ↦ by
      have hspin : unflattenSpins (γ t) j = t • EuclideanSpace.single α (1 : ℝ) := by
        ext β
        have hx_entry : x (finProdFinEquiv (j, β)) = 0 := by
          rw [← unflattenSpins_apply, hxa, PiLp.zero_apply]
        have ha_eq : finProdFinEquiv (j, α) = a := finProdFinEquiv.apply_symm_apply a
        simp only [γ, unflattenSpins_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hx_entry, zero_add, EuclideanSpace.single, PiLp.single_apply]
        have hiff : finProdFinEquiv (j, β) = a ↔ β = α := by
          rw [← ha_eq, finProdFinEquiv.apply_eq_iff_eq]; simp
        simp [hiff]
      have hnorm : ‖unflattenSpins (γ t) j‖ = t := by
        rw [hspin, norm_smul, Real.norm_of_nonneg ht.le, EuclideanSpace.single,
          PiLp.norm_single, norm_one, mul_one]
      have hcoord : (γ t) a = t := by
        have hxa_entry : x a = 0 := by
          have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u α) hxa
          have h2 : unflattenSpins x j α = x a := by
            rw [unflattenSpins_apply, show finProdFinEquiv (j, α) = a from
              finProdFinEquiv.apply_symm_apply a]
          rw [h2] at h1
          exact h1
        simp [γ, hxa_entry, EuclideanSpace.single]
      dsimp only [f]
      rw [spinRefMapFlat_apply]
      change ‖unflattenSpins (γ t) j‖⁻¹ * (γ t) a = 1
      rw [hnorm, hcoord, inv_mul_cancel₀ ht.ne']
    have htend1 : Tendsto (fun t ↦ f (γ t)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn fun t ht ↦ (hγ_val t ht).symm)
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique htend1 (hfx ▸ hγ_tend)
    norm_num at h10
  rw [coordJacobianMatrix_apply, fderiv_zero_of_not_differentiableAt hnot]
  simp

/-- Radial null-space property of `coordJacobianMatrix spinRefMapFlat x`: for every site
`i : Fin n`, `coordJacobianMatrix spinRefMapFlat x *ᵥ siteRadialVec x i = 0`. -/
theorem coordJacobianMatrix_spinRefMapFlat_mulVec_siteRadial {n : ℕ}
    (x : EuclideanSpace ℝ (Fin (n * 3))) (i : Fin n) :
    coordJacobianMatrix spinRefMapFlat x *ᵥ siteRadialVec x i = 0 := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  by_cases hxa : unflattenSpins x (finProdFinEquiv.symm a).1 = 0
  · exact Finset.sum_eq_zero fun b _ ↦ by
      rw [coordJacobianMatrix_spinRefMapFlat_zero_site hxa b, zero_mul]
  · by_cases hai : (finProdFinEquiv.symm a).1 = i
    · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hji : j = i
      · have haj : (finProdFinEquiv.symm a).1 = j := hai.trans hji.symm
        have hterm : ∀ β : Fin 3,
            coordJacobianMatrix spinRefMapFlat x a (finProdFinEquiv (j, β)) *
              siteRadialVec x i (finProdFinEquiv (j, β)) =
            ((if (finProdFinEquiv.symm a).2 = β then ‖unflattenSpins x j‖⁻¹ else 0) -
              unflattenSpins x j (finProdFinEquiv.symm a).2 *
                unflattenSpins x j β / ‖unflattenSpins x j‖ ^ 3) *
              unflattenSpins x j β := fun β ↦ by
          rw [coordJacobianMatrix_spinRefMapFlat_site_apply hxa,
            siteRadialVec_pair_apply, finProdFinEquiv.symm_apply_apply, haj,
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hji)), hji]
        simp_rw [hterm]
        have hnorm_ne : ‖unflattenSpins x j‖ ≠ 0 := norm_ne_zero_iff.mpr (by rwa [← haj])
        have hsq : ∑ β : Fin 3, unflattenSpins x j β * unflattenSpins x j β =
            ‖unflattenSpins x j‖ ^ 2 := by
          rw [norm_sq_euclideanSpace_eq_sum]
          exact Finset.sum_congr rfl fun β _ ↦ (sq _).symm
        let α := (finProdFinEquiv.symm a).2
        have hsum : (∑ β : Fin 3,
            ((if α = β then ‖unflattenSpins x j‖⁻¹ else 0) -
              unflattenSpins x j α * unflattenSpins x j β / ‖unflattenSpins x j‖ ^ 3) *
              unflattenSpins x j β) = 0 := by
          simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          rw [show (∑ β : Fin 3,
              unflattenSpins x j α * unflattenSpins x j β / ‖unflattenSpins x j‖ ^ 3 *
                unflattenSpins x j β) =
              unflattenSpins x j α *
                (∑ β : Fin 3, unflattenSpins x j β * unflattenSpins x j β) /
                  ‖unflattenSpins x j‖ ^ 3 by
            rw [Finset.mul_sum, Finset.sum_div]
            exact Finset.sum_congr rfl fun β _ ↦ by ring]
          rw [hsq]
          field_simp [hnorm_ne]
          ring
        exact hsum
      · exact Finset.sum_eq_zero fun β _ ↦ by
          rw [siteRadialVec_pair_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h)),
            mul_zero]
    · exact Finset.sum_eq_zero fun b _ ↦ by
        by_cases hbi : (finProdFinEquiv.symm b).1 = i
        · have hab : (finProdFinEquiv.symm a).1 ≠ (finProdFinEquiv.symm b).1 := by
            rw [hbi]; exact hai
          rw [coordJacobianMatrix_spinRefMapFlat_site_apply hxa b,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hab h)), zero_mul]
        · rw [siteRadialVec_apply,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hbi h)), mul_zero]

/-- Radial gauge null-space property of `spinPullbackMetric`: for any graph `G`, shift `ε`,
configuration `x`, and site `i : Fin n`, `spinPullbackMetric G ε x *ᵥ siteRadialVec x i = 0`. -/
theorem spinPullbackMetric_mulVec_siteRadial {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n * 3))) (i : Fin n) :
    spinPullbackMetric G ε x *ᵥ siteRadialVec x i = 0 := by
  rw [spinPullbackMetric_def, pullbackMetricMatrix_def, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, coordJacobianMatrix_spinRefMapFlat_mulVec_siteRadial,
    Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Chain-rule Fréchet gradient of the flattened spin cost `z ↦ spinCost G (unflattenSpins z)`
at any configuration `x` with all spins nonzero:
`∇ (fun z ↦ spinCost G (unflattenSpins z)) x = Jᵀ *ᵥ (spinHessianMatrix G *ᵥ y)`, where
`J = coordJacobianMatrix spinRefMapFlat x` and `y = (spinRefMapFlat x).ofLp`. -/
theorem hasGradientAt_spinCostFlat {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x : EuclideanSpace ℝ (Fin (n * 3))} (hx : ∀ i : Fin n, unflattenSpins x i ≠ 0) :
    HasGradientAt (fun z ↦ spinCost G (unflattenSpins z))
      (WithLp.toLp 2 ((coordJacobianMatrix spinRefMapFlat x)ᵀ *ᵥ
        (spinHessianMatrix G *ᵥ (spinRefMapFlat x).ofLp))) x := by
  have hcost : (fun z : EuclideanSpace ℝ (Fin (n * 3)) ↦ spinCost G (unflattenSpins z)) =
      (fun y ↦ spinRefCost G (unflattenSpins y)) ∘ spinRefMapFlat := by
    funext z
    rw [Function.comp_apply, spinCost_eq_spinRefCost, spinRefMapFlat_def,
      unflattenSpins_flattenSpins]
  have hdiff : DifferentiableAt ℝ (spinRefMapFlat (n := n)) x :=
    (hasFDerivAt_spinRefMapFlat hx).differentiableAt
  have hcomp := (hasGradientAt_spinRefCostFlat G (spinRefMapFlat x)).hasFDerivAt.comp x
    hdiff.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt, hcost]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply]
  have hv_eq : (fderiv ℝ (spinRefMapFlat (n := n)) x v).ofLp =
      coordJacobianMatrix spinRefMapFlat x *ᵥ v.ofLp := by
    ext a
    exact fderiv_apply_eq_coordJacobianMatrix_mulVec hdiff v a
  have hinner_lhs : inner ℝ (Matrix.toEuclideanLin (spinHessianMatrix G) (spinRefMapFlat x))
      (fderiv ℝ (spinRefMapFlat (n := n)) x v) =
      (spinHessianMatrix G *ᵥ (spinRefMapFlat x).ofLp) ⬝ᵥ
        (coordJacobianMatrix spinRefMapFlat x *ᵥ v.ofLp) := by
    rw [inner_euclideanSpace_eq_sum]
    change (∑ a : Fin (n * 3), (spinHessianMatrix G *ᵥ (spinRefMapFlat x).ofLp) a *
      (fderiv ℝ (spinRefMapFlat (n := n)) x v).ofLp a) = _
    rw [hv_eq]
    rfl
  change inner ℝ (Matrix.toEuclideanLin (spinHessianMatrix G) (spinRefMapFlat x))
      (fderiv ℝ (spinRefMapFlat (n := n)) x v) =
    inner ℝ (WithLp.toLp 2 ((coordJacobianMatrix spinRefMapFlat x)ᵀ *ᵥ
      (spinHessianMatrix G *ᵥ (spinRefMapFlat x).ofLp))) v
  rw [hinner_lhs, inner_euclideanSpace_eq_sum]
  change (spinHessianMatrix G *ᵥ (spinRefMapFlat x).ofLp) ⬝ᵥ
      (coordJacobianMatrix spinRefMapFlat x *ᵥ v.ofLp) =
    ((coordJacobianMatrix spinRefMapFlat x)ᵀ *ᵥ
      (spinHessianMatrix G *ᵥ (spinRefMapFlat x).ofLp)) ⬝ᵥ v.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- **Rank-deficient pseudoinverse pushforward theorem for `spinPullbackMetric`**: for any
interaction graph `G`, `PosDef` regularized reference Hessian `G_Y := regHessianMatrix
(spinHessianMatrix G) ε`, configuration `x`, and reference gradient `g_Lbar`,
`dx_pinv := pinvPullbackNgdDir J G_Y g_Lbar` solves the singular normal equation
`spinPullbackMetric G ε x *ᵥ dx_pinv = -(Jᵀ *ᵥ g_Lbar)`, pushes forward to the `G_Y`-orthogonal
projection `-rangeOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)`, is orthogonal to every nonzero site
radial gauge vector `siteRadialVec x i`, and achieves strict descent whenever
`Jᵀ *ᵥ g_Lbar ≠ 0`. -/
theorem spinPullbackMetric_pinv_pushforward {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε : ℝ} (hpos : (regHessianMatrix (spinHessianMatrix G) ε).PosDef)
    (x : EuclideanSpace ℝ (Fin (n * 3))) (g_Lbar : Fin (n * 3) → ℝ) :
    let J := coordJacobianMatrix spinRefMapFlat x
    let G_Y := regHessianMatrix (spinHessianMatrix G) ε
    let dx_pinv := pinvPullbackNgdDir J G_Y g_Lbar
    spinPullbackMetric G ε x *ᵥ dx_pinv = -(Jᵀ *ᵥ g_Lbar) ∧
      J *ᵥ dx_pinv = -rangeOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar) ∧
      (∀ i : Fin n, unflattenSpins x i ≠ 0 → siteRadialVec x i ⬝ᵥ dx_pinv = 0) ∧
      (Jᵀ *ᵥ g_Lbar ≠ 0 → (Jᵀ *ᵥ g_Lbar) ⬝ᵥ dx_pinv < 0) := by
  intro J G_Y dx_pinv
  have hnormal_raw : pullbackMetricMatrix J G_Y *ᵥ dx_pinv = -(Jᵀ *ᵥ g_Lbar) :=
    pullbackMetricMatrix_mulVec_pinvPullbackNgdDir J hpos g_Lbar
  have hnormal : spinPullbackMetric G ε x *ᵥ dx_pinv = -(Jᵀ *ᵥ g_Lbar) := by
    rw [spinPullbackMetric_def]; exact hnormal_raw
  have hpush : J *ᵥ dx_pinv = -rangeOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar) :=
    mulVec_eq_neg_rangeOrthProjMatrix_of_pullbackMetricMatrix hpos g_Lbar dx_pinv hnormal_raw
  have horth : ∀ i : Fin n, unflattenSpins x i ≠ 0 → siteRadialVec x i ⬝ᵥ dx_pinv = 0 := by
    intro i _
    have hker : siteRadialVec x i ∈ LinearMap.ker (CFC.sqrt G_Y * J).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec,
        coordJacobianMatrix_spinRefMapFlat_mulVec_siteRadial x i, Matrix.mulVec_zero]
    exact pinvPullbackNgdDir_orth_ker J G_Y g_Lbar hker
  have hdescent : Jᵀ *ᵥ g_Lbar ≠ 0 → (Jᵀ *ᵥ g_Lbar) ⬝ᵥ dx_pinv < 0 := fun hg ↦
    dotProduct_neg_pullbackNgd_lt_zero hpos hg dx_pinv hnormal_raw
  exact ⟨hnormal, hpush, horth, hdescent⟩

/-- Specialization of `spinPullbackMetric_pinv_pushforward` for any regularization parameter
`1 < ε`. -/
theorem spinPullbackMetric_pinv_pushforward_of_one_lt {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {ε : ℝ} (hε : 1 < ε)
    (x : EuclideanSpace ℝ (Fin (n * 3))) (g_Lbar : Fin (n * 3) → ℝ) :
    spinPullbackMetric G ε x *ᵥ pinvPullbackNgdDir (coordJacobianMatrix spinRefMapFlat x)
        (regHessianMatrix (spinHessianMatrix G) ε) g_Lbar =
      -((coordJacobianMatrix spinRefMapFlat x)ᵀ *ᵥ g_Lbar) ∧
      coordJacobianMatrix spinRefMapFlat x *ᵥ
          pinvPullbackNgdDir (coordJacobianMatrix spinRefMapFlat x)
            (regHessianMatrix (spinHessianMatrix G) ε) g_Lbar =
        -rangeOrthProjMatrix (coordJacobianMatrix spinRefMapFlat x)
            (regHessianMatrix (spinHessianMatrix G) ε) *ᵥ
          ((regHessianMatrix (spinHessianMatrix G) ε)⁻¹ *ᵥ g_Lbar) ∧
      (∀ i : Fin n, unflattenSpins x i ≠ 0 →
        siteRadialVec x i ⬝ᵥ pinvPullbackNgdDir (coordJacobianMatrix spinRefMapFlat x)
          (regHessianMatrix (spinHessianMatrix G) ε) g_Lbar = 0) ∧
      ((coordJacobianMatrix spinRefMapFlat x)ᵀ *ᵥ g_Lbar ≠ 0 →
        ((coordJacobianMatrix spinRefMapFlat x)ᵀ *ᵥ g_Lbar) ⬝ᵥ
          pinvPullbackNgdDir (coordJacobianMatrix spinRefMapFlat x)
            (regHessianMatrix (spinHessianMatrix G) ε) g_Lbar < 0) :=
  spinPullbackMetric_pinv_pushforward G
    (posDef_regHessianMatrix_spinHessianMatrix_of_one_lt G hε) x g_Lbar

/-- Specialization of `spinPullbackMetric_pinv_pushforward` for any regularization parameter
`2 < ε`. -/
theorem spinPullbackMetric_pinv_pushforward_of_two_lt {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {ε : ℝ} (hε : 2 < ε)
    (x : EuclideanSpace ℝ (Fin (n * 3))) (g_Lbar : Fin (n * 3) → ℝ) :
    let J := coordJacobianMatrix spinRefMapFlat x
    let G_Y := regHessianMatrix (spinHessianMatrix G) ε
    let dx_pinv := pinvPullbackNgdDir J G_Y g_Lbar
    spinPullbackMetric G ε x *ᵥ dx_pinv = -(Jᵀ *ᵥ g_Lbar) ∧
      J *ᵥ dx_pinv = -rangeOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar) ∧
      (∀ i : Fin n, unflattenSpins x i ≠ 0 → siteRadialVec x i ⬝ᵥ dx_pinv = 0) ∧
      (Jᵀ *ᵥ g_Lbar ≠ 0 → (Jᵀ *ᵥ g_Lbar) ⬝ᵥ dx_pinv < 0) :=
  spinPullbackMetric_pinv_pushforward G (posDef_regHessianMatrix_spinHessianMatrix G hε) x g_Lbar

/-- Two-spin pullback metric and pseudoinverse witness at `G = ⊤`, `ε = 3`, `x₀ = flattenSpins S₀`,
and transverse tangent vector `v = flattenSpins (fun _ ↦ e₁)`: `spinPullbackMetric G 3 x₀` is
nonzero, strictly positive on `v`, annihilates both site radial vectors `siteRadialVec x₀ 0` and
`siteRadialVec x₀ 1`, and `pinvPullbackNgdDir` solves the singular normal system with strict
descent for `g_Lbar = v.ofLp`. -/
theorem heisenberg_two_spin_pullback_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let S₀ : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦
      if i = 0 then EuclideanSpace.single 0 (1 : ℝ) else EuclideanSpace.single 0 (-1 : ℝ)
    let x₀ := flattenSpins S₀
    let v := flattenSpins fun _ ↦ EuclideanSpace.single 1 (1 : ℝ)
    let J := coordJacobianMatrix spinRefMapFlat x₀
    let G_Y := regHessianMatrix (spinHessianMatrix G) 3
    let dx_pinv := pinvPullbackNgdDir J G_Y v.ofLp
    spinPullbackMetric G 3 x₀ ≠ 0 ∧
      0 < v.ofLp ⬝ᵥ (spinPullbackMetric G 3 x₀ *ᵥ v.ofLp) ∧
      siteRadialVec x₀ 0 ≠ 0 ∧
      siteRadialVec x₀ 1 ≠ 0 ∧
      spinPullbackMetric G 3 x₀ *ᵥ siteRadialVec x₀ 0 = 0 ∧
      spinPullbackMetric G 3 x₀ *ᵥ siteRadialVec x₀ 1 = 0 ∧
      spinPullbackMetric G 3 x₀ *ᵥ dx_pinv = -(Jᵀ *ᵥ v.ofLp) ∧
      J *ᵥ dx_pinv = -rangeOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ v.ofLp) ∧
      siteRadialVec x₀ 0 ⬝ᵥ dx_pinv = 0 ∧
      siteRadialVec x₀ 1 ⬝ᵥ dx_pinv = 0 ∧
      Jᵀ *ᵥ v.ofLp ≠ 0 ∧
      (Jᵀ *ᵥ v.ofLp) ⬝ᵥ dx_pinv < 0 := by
  intro G S₀ x₀ v J G_Y dx_pinv
  have hpos_GY : G_Y.PosDef := posDef_regHessianMatrix_spinHessianMatrix G (by norm_num)
  have hx₀_unflat : ∀ i : Fin 2, unflattenSpins x₀ i = S₀ i := fun i ↦ by
    simp [x₀]
  have hx₀_ne : ∀ i : Fin 2, unflattenSpins x₀ i ≠ 0 := fun i ↦ by
    rw [hx₀_unflat i]
    fin_cases i
    · intro h0; have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h0
      simp [S₀, EuclideanSpace.single] at this
    · intro h0; have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h0
      simp [S₀, EuclideanSpace.single] at this
  have hnorm_S₀ : ∀ i : Fin 2, ‖unflattenSpins x₀ i‖ = 1 := fun i ↦ by
    rw [hx₀_unflat i]
    fin_cases i <;> simp [S₀, EuclideanSpace.single, PiLp.norm_single]
  have hJv : J *ᵥ v.ofLp = v.ofLp := by
    ext a
    rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    rcases hia : finProdFinEquiv.symm a with ⟨i, α⟩
    have ha_eq : a = finProdFinEquiv (i, α) := by
      rw [← hia, finProdFinEquiv.apply_symm_apply]
    rw [Finset.sum_eq_single i]
    · simp only [Fin.sum_univ_three]
      have ha1 : (finProdFinEquiv.symm a).1 = i := by rw [hia]
      have ha2 : (finProdFinEquiv.symm a).2 = α := by rw [hia]
      dsimp only [J]
      rw [coordJacobianMatrix_spinRefMapFlat_apply hx₀_ne a (finProdFinEquiv (i, 0)),
        coordJacobianMatrix_spinRefMapFlat_apply hx₀_ne a (finProdFinEquiv (i, 1)),
        coordJacobianMatrix_spinRefMapFlat_apply hx₀_ne a (finProdFinEquiv (i, 2))]
      simp only [finProdFinEquiv.symm_apply_apply, ha1, ha2, ↓reduceIte, hnorm_S₀ i, inv_one,
        one_pow, div_one]
      have hv0 : v.ofLp (finProdFinEquiv (i, 0)) = 0 := by
        simp [v, flattenSpins_apply, EuclideanSpace.single]
      have hv1 : v.ofLp (finProdFinEquiv (i, 1)) = 1 := by
        simp [v, flattenSpins_apply, EuclideanSpace.single]
      have hv2 : v.ofLp (finProdFinEquiv (i, 2)) = 0 := by
        simp [v, flattenSpins_apply, EuclideanSpace.single]
      have hS1 : unflattenSpins x₀ i 1 = 0 := by
        rw [hx₀_unflat i]
        fin_cases i <;> simp [S₀, EuclideanSpace.single]
      have hva : v.ofLp a = if α = 1 then 1 else 0 := by
        rw [ha_eq]; simp [v, flattenSpins_apply, EuclideanSpace.single]
      rw [hv0, hv1, hv2, hS1, hva]
      fin_cases α <;> norm_num
    · intro j _ hji
      exact Finset.sum_eq_zero fun β _ ↦ by
        dsimp only [J]
        rw [coordJacobianMatrix_spinRefMapFlat_apply hx₀_ne a (finProdFinEquiv (j, β)),
          finProdFinEquiv.symm_apply_apply,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hji.symm (by rwa [hia] at h))), zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  have hJ_symm : Jᵀ = J := by
    ext a b
    dsimp only [J]
    rw [Matrix.transpose_apply, coordJacobianMatrix_spinRefMapFlat_apply hx₀_ne b a,
      coordJacobianMatrix_spinRefMapFlat_apply hx₀_ne a b]
    by_cases hab : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
    · have hab' : (finProdFinEquiv.symm b).1 = (finProdFinEquiv.symm a).1 := hab.symm
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hab')),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hab))]
      have hspin_eq : unflattenSpins x₀ (finProdFinEquiv.symm b).1 =
          unflattenSpins x₀ (finProdFinEquiv.symm a).1 := congrArg (unflattenSpins x₀) hab'
      rw [hspin_eq, mul_comm (unflattenSpins x₀ _ (finProdFinEquiv.symm b).2)]
      by_cases heq2 : (finProdFinEquiv.symm b).2 = (finProdFinEquiv.symm a).2
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq2)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq2.symm))]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (heq2 h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (heq2 h.symm))]
    · have hab' : (finProdFinEquiv.symm b).1 ≠ (finProdFinEquiv.symm a).1 := Ne.symm hab
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hab' h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hab h))]
  have hJTv : Jᵀ *ᵥ v.ofLp = v.ofLp := by rw [hJ_symm, hJv]
  have hv_ne : v.ofLp ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : Fin (2 * 3) → ℝ ↦ f (finProdFinEquiv (0, 1))) h0
    change v (finProdFinEquiv (0, 1)) = 0 at h1
    simp [v, flattenSpins_apply, EuclideanSpace.single] at h1
  have hJTv_ne : Jᵀ *ᵥ v.ofLp ≠ 0 := by rwa [hJTv]
  have hquad_pos : 0 < v.ofLp ⬝ᵥ (spinPullbackMetric G 3 x₀ *ᵥ v.ofLp) := by
    have heq : v.ofLp ⬝ᵥ (spinPullbackMetric G 3 x₀ *ᵥ v.ofLp) =
        (J *ᵥ v.ofLp) ⬝ᵥ (G_Y *ᵥ (J *ᵥ v.ofLp)) := by
      dsimp only [J, G_Y]
      rw [spinPullbackMetric_def, pullbackMetricMatrix_def, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [heq, hJv]
    exact hpos_GY.dotProduct_mulVec_pos hv_ne
  have hmetric_ne : spinPullbackMetric G 3 x₀ ≠ 0 := by
    intro h0
    rw [h0, Matrix.zero_mulVec, dotProduct_zero] at hquad_pos
    exact lt_irrefl 0 hquad_pos
  have hrad0_ne : siteRadialVec x₀ 0 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : Fin (2 * 3) → ℝ ↦ f (finProdFinEquiv (0, 0))) h0
    change siteRadialVec x₀ 0 (finProdFinEquiv (0, 0)) = 0 at h1
    rw [siteRadialVec_pair_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      hx₀_unflat 0] at h1
    simp [S₀, EuclideanSpace.single] at h1
  have hrad1_ne : siteRadialVec x₀ 1 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : Fin (2 * 3) → ℝ ↦ f (finProdFinEquiv (1, 0))) h0
    change siteRadialVec x₀ 1 (finProdFinEquiv (1, 0)) = 0 at h1
    rw [siteRadialVec_pair_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      hx₀_unflat 1] at h1
    simp [S₀, EuclideanSpace.single] at h1
  obtain ⟨hnormal, hpush, horth, hdescent⟩ :=
    spinPullbackMetric_pinv_pushforward G hpos_GY x₀ v.ofLp
  exact ⟨hmetric_ne, hquad_pos, hrad0_ne, hrad1_ne,
    spinPullbackMetric_mulVec_siteRadial G 3 x₀ 0,
    spinPullbackMetric_mulVec_siteRadial G 3 x₀ 1,
    hnormal, hpush, horth 0 (hx₀_ne 0), horth 1 (hx₀_ne 1), hJTv_ne, hdescent hJTv_ne⟩

end ClassicalHeisenbergSpin

end Papers.arxiv_2210_02764

end

end
