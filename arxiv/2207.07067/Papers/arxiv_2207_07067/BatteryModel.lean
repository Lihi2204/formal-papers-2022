module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Tyrone Vincent, Eilyan
   Bitar, "An Efficient Method for Quantifying the Aggregate Flexibility of Plug-in Electric
   Vehicle Populations", arXiv:2207.07067 (v3), https://arxiv.org/abs/2207.07067. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Order.Compact

/-!
# EV Charging Dynamics, Generalized Battery Models, and Base Sets

Formalizes the EV charging dynamics, generalized battery models, aggregate Minkowski sums,
average base polytopes, and structure-preserving transformations from Feras Al Taha, Tyrone
Vincent, and Eilyan Bitar, *"An Efficient Method for Quantifying the Aggregate Flexibility of
Plug-in Electric Vehicle Populations"* (`arXiv:2207.07067v3`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `energyDynamicsMatrix`, `netEnergyTrajectory`, `det_energyDynamicsMatrix`,
  `isUnit_energyDynamicsMatrix`, `eq_netEnergyTrajectory_of_recurrence`.
- `batteryMatrix`, `batteryRHS`, `generalizedBatterySet`, `mem_generalizedBatterySet_iff`,
  `isCompact_generalizedBatterySet`, `isConvexPolyhedron_generalizedBatterySet`.
- `aggregateSet`, `convex_aggregateSet`, `isCompact_aggregateSet`, `affineImage`,
  `affineImage_matrixPolyhedron`, `affineImage_comp`, `affineImage_sum_aggregateSet`.
- `avgVec`, `basePolyhedron`, `aggregateSet_matrixPolyhedron_subset_nsmul`,
  `aggregateSet_const_eq_nsmul_of_convex`, `IsStructurePreserving`,
  `affineImage_homothety_generalizedBatterySet`, `exists_affineImage_not_isStructurePreserving`.

## Source correspondence

- `model.tex`: Section II, Eqs. (1)–(3), (8)–(9), (11)–(12), and Definition 1.
-/

public section

open scoped Matrix Pointwise

namespace Papers.arxiv_2207_07067

/-! ### 1. EV Charging Dynamics and Lower Triangular Matrix -/

/-- Lower triangular energy accumulation matrix `L ∈ ℝ^{T × T}` with `L i j = δ` for `j ≤ i`. -/
def energyDynamicsMatrix (T : ℕ) (δ : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun i j ↦ if j ≤ i then δ else 0

lemma energyDynamicsMatrix_def (T : ℕ) (δ : ℝ) :
    energyDynamicsMatrix T δ = Matrix.of fun i j ↦ if j ≤ i then δ else 0 := by rfl

@[simp, grind =] lemma energyDynamicsMatrix_apply (T : ℕ) (δ : ℝ) (i j : Fin T) :
    energyDynamicsMatrix T δ i j = if j ≤ i then δ else 0 := by rfl

/-- Cumulative sum evaluation of `energyDynamicsMatrix T δ *ᵥ u`. -/
theorem energyDynamicsMatrix_mulVec_apply {T : ℕ} (δ : ℝ) (u : Fin T → ℝ) (i : Fin T) :
    (energyDynamicsMatrix T δ *ᵥ u) i = ∑ j ∈ Finset.univ.filter (· ≤ i), u j * δ := by
  simp only [Matrix.mulVec, dotProduct, energyDynamicsMatrix_apply, ite_mul, zero_mul,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [mul_comm]

/-- The dynamics matrix `energyDynamicsMatrix T δ` is lower triangular. -/
theorem isLowerTriangular_energyDynamicsMatrix (T : ℕ) (δ : ℝ) :
    (energyDynamicsMatrix T δ).IsLowerTriangular := fun _ _ hij ↦ by
  simp [not_le.mpr (OrderDual.toDual_lt_toDual.mp hij)]

/-- The determinant of `energyDynamicsMatrix T δ` equals `δ ^ T`. -/
theorem det_energyDynamicsMatrix (T : ℕ) (δ : ℝ) : (energyDynamicsMatrix T δ).det = δ ^ T := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_energyDynamicsMatrix T δ)]; simp

/-- For nonzero step length `δ ≠ 0`, `energyDynamicsMatrix T δ` has nonzero determinant. -/
theorem det_energyDynamicsMatrix_ne_zero {T : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    (energyDynamicsMatrix T δ).det ≠ 0 :=
  (det_energyDynamicsMatrix T δ).symm ▸ pow_ne_zero T hδ

/-- For nonzero step length `δ ≠ 0`, `energyDynamicsMatrix T δ` is invertible (`IsUnit`). -/
theorem isUnit_energyDynamicsMatrix {T : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    IsUnit (energyDynamicsMatrix T δ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (det_energyDynamicsMatrix_ne_zero hδ).isUnit

/-- For nonzero step length `δ ≠ 0`, `(energyDynamicsMatrix T δ).mulVec` is bijective. -/
theorem mulVec_bijective_energyDynamicsMatrix {T : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    Function.Bijective (energyDynamicsMatrix T δ).mulVec :=
  ⟨Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_energyDynamicsMatrix hδ),
    Matrix.mulVec_surjective_iff_isUnit.mpr (isUnit_energyDynamicsMatrix hδ)⟩

/-- Net energy trajectory `(x(0), ..., x(T))` with `x(0) = 0` and `(x(1), ..., x(T)) = L *ᵥ u`. -/
def netEnergyTrajectory {T : ℕ} (δ : ℝ) (u : Fin T → ℝ) : Fin (T + 1) → ℝ :=
  Fin.cases (motive := fun _ ↦ ℝ) 0 fun i ↦ (energyDynamicsMatrix T δ *ᵥ u) i

lemma netEnergyTrajectory_def {T : ℕ} (δ : ℝ) (u : Fin T → ℝ) :
    netEnergyTrajectory δ u =
      Fin.cases (motive := fun _ ↦ ℝ) 0 fun i ↦ (energyDynamicsMatrix T δ *ᵥ u) i := by rfl

@[simp, grind =] lemma netEnergyTrajectory_zero {T : ℕ} (δ : ℝ) (u : Fin T → ℝ) :
    netEnergyTrajectory δ u 0 = 0 := by rw [netEnergyTrajectory_def]; simp

@[simp, grind =] lemma netEnergyTrajectory_succ {T : ℕ} (δ : ℝ) (u : Fin T → ℝ) (i : Fin T) :
    netEnergyTrajectory δ u i.succ = (energyDynamicsMatrix T δ *ᵥ u) i := by
  rw [netEnergyTrajectory_def]; simp

/-- `netEnergyTrajectory δ u` satisfies `x(t + 1) = x(t) + u(t) * δ` for every `t : Fin T`. -/
theorem netEnergyTrajectory_step {T : ℕ} (δ : ℝ) (u : Fin T → ℝ) (t : Fin T) :
    netEnergyTrajectory δ u t.succ = netEnergyTrajectory δ u t.castSucc + u t * δ := by
  rw [netEnergyTrajectory_succ, energyDynamicsMatrix_mulVec_apply]
  rcases Nat.eq_zero_or_pos t.1 with ht0 | htp
  · have hf : Finset.univ.filter (fun j : Fin T ↦ j ≤ t) = {t} := by
      ext j; simp [Fin.le_def, Fin.ext_iff, ht0]
    rw [show t.castSucc = 0 from Fin.ext ht0, netEnergyTrajectory_zero, zero_add, hf,
      Finset.sum_singleton]
  · let pm : Fin T := ⟨t.1 - 1, by omega⟩
    have hf : Finset.univ.filter (fun j : Fin T ↦ j ≤ t) =
        insert t (Finset.univ.filter (fun j : Fin T ↦ j ≤ pm)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff, pm]; omega
    have hnot : t ∉ Finset.univ.filter (fun j : Fin T ↦ j ≤ pm) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, pm]; omega
    rw [hf, Finset.sum_insert hnot, show t.castSucc = pm.succ from Fin.ext (by simp [pm]; omega),
      netEnergyTrajectory_succ, energyDynamicsMatrix_mulVec_apply, add_comm]

/-- Any trajectory satisfying `x 0 = 0` and `x(t + 1) = x(t) + u(t) * δ` equals
`netEnergyTrajectory δ u`. -/
theorem eq_netEnergyTrajectory_of_recurrence {T : ℕ} (δ : ℝ) (u : Fin T → ℝ)
    {x : Fin (T + 1) → ℝ} (hx0 : x 0 = 0)
    (hstep : ∀ t : Fin T, x t.succ = x t.castSucc + u t * δ) : x = netEnergyTrajectory δ u := by
  ext k; refine Fin.induction (by rw [hx0, netEnergyTrajectory_zero]) ?_ k
  intro i hi; rw [hstep i, hi, netEnergyTrajectory_step]

/-- Any trajectory with `x 0 = 0` and `x(t + 1) = x(t) + u(t) * δ` satisfies
`x(t + 1) = (L *ᵥ u) t`. -/
theorem eq_energyDynamicsMatrix_mulVec_of_recurrence {T : ℕ} (δ : ℝ) (u : Fin T → ℝ)
    {x : Fin (T + 1) → ℝ} (hx0 : x 0 = 0)
    (hstep : ∀ t : Fin T, x t.succ = x t.castSucc + u t * δ) (i : Fin T) :
    x i.succ = (energyDynamicsMatrix T δ *ᵥ u) i := by
  rw [eq_netEnergyTrajectory_of_recurrence δ u hx0 hstep, netEnergyTrajectory_succ]

/-! ### 2. Generalized Battery Models -/

/-- Half-space matrix `H = (L, -L, I_T, -I_T) ∈ ℝ^{(4 × T) × T}` of a battery model. -/
def batteryMatrix (T : ℕ) (δ : ℝ) : Matrix (Fin 4 × Fin T) (Fin T) ℝ :=
  Matrix.of fun r j ↦ match r.1 with
    | 0 => energyDynamicsMatrix T δ r.2 j | 1 => -energyDynamicsMatrix T δ r.2 j
    | 2 => (1 : Matrix (Fin T) (Fin T) ℝ) r.2 j | 3 => -(1 : Matrix (Fin T) (Fin T) ℝ) r.2 j

lemma batteryMatrix_def (T : ℕ) (δ : ℝ) :
    batteryMatrix T δ = Matrix.of fun r j ↦ match r.1 with
      | 0 => energyDynamicsMatrix T δ r.2 j | 1 => -energyDynamicsMatrix T δ r.2 j
      | 2 => (1 : Matrix (Fin T) (Fin T) ℝ) r.2 j
      | 3 => -(1 : Matrix (Fin T) (Fin T) ℝ) r.2 j := by rfl

@[simp, grind =] lemma batteryMatrix_mulVec_zero {T : ℕ} (δ : ℝ) (u : Fin T → ℝ) (t : Fin T) :
    (batteryMatrix T δ *ᵥ u) (0, t) = (energyDynamicsMatrix T δ *ᵥ u) t := by
  simp [batteryMatrix_def, Matrix.mulVec, dotProduct]
@[simp, grind =] lemma batteryMatrix_mulVec_one {T : ℕ} (δ : ℝ) (u : Fin T → ℝ) (t : Fin T) :
    (batteryMatrix T δ *ᵥ u) (1, t) = -((energyDynamicsMatrix T δ *ᵥ u) t) := by
  simp [batteryMatrix_def, Matrix.mulVec, dotProduct]
@[simp, grind =] lemma batteryMatrix_mulVec_two {T : ℕ} (δ : ℝ) (u : Fin T → ℝ) (t : Fin T) :
    (batteryMatrix T δ *ᵥ u) (2, t) = u t := by
  simp [batteryMatrix_def, Matrix.mulVec, dotProduct, Matrix.one_apply]
@[simp, grind =] lemma batteryMatrix_mulVec_three {T : ℕ} (δ : ℝ) (u : Fin T → ℝ) (t : Fin T) :
    (batteryMatrix T δ *ᵥ u) (3, t) = -u t := by
  simp [batteryMatrix_def, Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- Right-hand side vector `h = (xMax, -xMin, uMax, -uMin)` of a generalized battery model. -/
def batteryRHS {T : ℕ} (uMin uMax xMin xMax : Fin T → ℝ) : Fin 4 × Fin T → ℝ :=
  fun r ↦ match r.1 with | 0 => xMax r.2 | 1 => -xMin r.2 | 2 => uMax r.2 | 3 => -uMin r.2

lemma batteryRHS_def {T : ℕ} (uMin uMax xMin xMax : Fin T → ℝ) :
    batteryRHS uMin uMax xMin xMax = fun r ↦ match r.1 with
      | 0 => xMax r.2 | 1 => -xMin r.2 | 2 => uMax r.2 | 3 => -uMin r.2 := by rfl

@[simp, grind =] lemma batteryRHS_apply_zero {T : ℕ} (uMin uMax xMin xMax : Fin T → ℝ)
    (t : Fin T) : batteryRHS uMin uMax xMin xMax (0, t) = xMax t := by rfl
@[simp, grind =] lemma batteryRHS_apply_one {T : ℕ} (uMin uMax xMin xMax : Fin T → ℝ)
    (t : Fin T) : batteryRHS uMin uMax xMin xMax (1, t) = -xMin t := by rfl
@[simp, grind =] lemma batteryRHS_apply_two {T : ℕ} (uMin uMax xMin xMax : Fin T → ℝ)
    (t : Fin T) : batteryRHS uMin uMax xMin xMax (2, t) = uMax t := by rfl
@[simp, grind =] lemma batteryRHS_apply_three {T : ℕ} (uMin uMax xMin xMax : Fin T → ℝ)
    (t : Fin T) : batteryRHS uMin uMax xMin xMax (3, t) = -uMin t := by rfl

lemma batteryRHS_smul {T : ℕ} (α : ℝ) (uMin uMax xMin xMax : Fin T → ℝ) :
    α • batteryRHS uMin uMax xMin xMax =
      batteryRHS (α • uMin) (α • uMax) (α • xMin) (α • xMax) := by
  ext ⟨b, t⟩; fin_cases b <;> simp [Pi.smul_apply, smul_eq_mul]

lemma batteryRHS_sum {ι : Type*} [Fintype ι] {T : ℕ} (uMin uMax xMin xMax : ι → Fin T → ℝ) :
    (∑ i : ι, batteryRHS (uMin i) (uMax i) (xMin i) (xMax i)) =
      batteryRHS (∑ i, uMin i) (∑ i, uMax i) (∑ i, xMin i) (∑ i, xMax i) := by
  ext ⟨b, t⟩; fin_cases b <;> simp [Finset.sum_apply, Finset.sum_neg_distrib]

/-- Individual EV flexibility set `U_i = {u | H u ≤ h_i}` via `Matrix.matrixPolyhedron`. -/
def generalizedBatterySet {T : ℕ} (δ : ℝ) (uMin uMax xMin xMax : Fin T → ℝ) :
    Set (Fin T → ℝ) :=
  Matrix.matrixPolyhedron (batteryMatrix T δ) (batteryRHS uMin uMax xMin xMax)

lemma generalizedBatterySet_def {T : ℕ} (δ : ℝ) (uMin uMax xMin xMax : Fin T → ℝ) :
    generalizedBatterySet δ uMin uMax xMin xMax =
      Matrix.matrixPolyhedron (batteryMatrix T δ) (batteryRHS uMin uMax xMin xMax) := by rfl

@[simp, grind =] theorem mem_generalizedBatterySet_iff {T : ℕ} {δ : ℝ}
    {uMin uMax xMin xMax u : Fin T → ℝ} :
    u ∈ generalizedBatterySet δ uMin uMax xMin xMax ↔
      uMin ≤ u ∧ u ≤ uMax ∧ xMin ≤ energyDynamicsMatrix T δ *ᵥ u ∧
        energyDynamicsMatrix T δ *ᵥ u ≤ xMax := by
  rw [generalizedBatterySet_def, Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Prod.forall]
  refine ⟨fun h ↦ ⟨fun t ↦ by simpa [neg_le_neg_iff] using h 3 t, fun t ↦ by simpa using h 2 t,
    fun t ↦ by simpa [neg_le_neg_iff] using h 1 t, fun t ↦ by simpa using h 0 t⟩, ?_⟩
  rintro ⟨huMin, huMax, hxMin, hxMax⟩ b t
  fin_cases b <;> simp [huMin t, huMax t, hxMin t, hxMax t]

/-- Interval membership characterization `u ∈ [uMin, uMax] ∧ L *ᵥ u ∈ [xMin, xMax]`. -/
theorem mem_generalizedBatterySet_Icc_iff {T : ℕ} {δ : ℝ} {uMin uMax xMin xMax u : Fin T → ℝ} :
    u ∈ generalizedBatterySet δ uMin uMax xMin xMax ↔
      u ∈ Set.Icc uMin uMax ∧ energyDynamicsMatrix T δ *ᵥ u ∈ Set.Icc xMin xMax := by
  simp [Set.mem_Icc, and_assoc]

/-- A generalized battery set equals `[uMin, uMax] ∩ L⁻¹([xMin, xMax])`. -/
theorem generalizedBatterySet_eq_Icc_inter {T : ℕ} (δ : ℝ) (uMin uMax xMin xMax : Fin T → ℝ) :
    generalizedBatterySet δ uMin uMax xMin xMax =
      Set.Icc uMin uMax ∩ ((energyDynamicsMatrix T δ).mulVec ⁻¹' Set.Icc xMin xMax) := by
  ext u; exact mem_generalizedBatterySet_Icc_iff

/-- Every generalized battery set is convex. -/
theorem convex_generalizedBatterySet {T : ℕ} (δ : ℝ) (uMin uMax xMin xMax : Fin T → ℝ) :
    Convex ℝ (generalizedBatterySet δ uMin uMax xMin xMax) := by
  rw [generalizedBatterySet_def]; exact Matrix.convex_matrixPolyhedron _ _

/-- Every generalized battery set is closed in `Fin T → ℝ`. -/
theorem isClosed_generalizedBatterySet {T : ℕ} (δ : ℝ) (uMin uMax xMin xMax : Fin T → ℝ) :
    IsClosed (generalizedBatterySet δ uMin uMax xMin xMax) := by
  rw [generalizedBatterySet_def]; exact Matrix.isClosed_matrixPolyhedron _ _

/-- Every generalized battery set is compact in `Fin T → ℝ`. -/
theorem isCompact_generalizedBatterySet {T : ℕ} (δ : ℝ) (uMin uMax xMin xMax : Fin T → ℝ) :
    IsCompact (generalizedBatterySet δ uMin uMax xMin xMax) :=
  IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Set.Icc uMin uMax))
    (isClosed_generalizedBatterySet δ _ _ _ _)
    fun _ hu ↦ (mem_generalizedBatterySet_Icc_iff.mp hu).1

/-- Every generalized battery set is metrically bounded. -/
theorem isBounded_generalizedBatterySet {T : ℕ} (δ : ℝ) (uMin uMax xMin xMax : Fin T → ℝ) :
    Bornology.IsBounded (generalizedBatterySet δ uMin uMax xMin xMax) :=
  (isCompact_generalizedBatterySet δ uMin uMax xMin xMax).isBounded

/-- Every generalized battery set is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_generalizedBatterySet {T : ℕ} (δ : ℝ)
    (uMin uMax xMin xMax : Fin T → ℝ) :
    TauCeti.IsConvexPolyhedron (generalizedBatterySet δ uMin uMax xMin xMax) := by
  rw [generalizedBatterySet_def, Matrix.matrixPolyhedron_eq_tauCeti_polyhedron]
  let g (r : Fin 4 × Fin T) : (Fin T → ℝ) →ᴬ[ℝ] ℝ :=
    (∑ j : Fin T, batteryMatrix T δ r j • ContinuousLinearMap.proj j).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (Fin T → ℝ) (batteryRHS uMin uMax xMin xMax r)
  have heq : TauCeti.polyhedron
        (fun r ↦ -(LinearMap.proj r ∘ₗ (batteryMatrix T δ).mulVecLin))
        (-batteryRHS uMin uMax xMin xMax) = {u : Fin T → ℝ | ∀ r, g r u ≤ 0} := by
    ext u; simp [TauCeti.mem_polyhedron, g, Matrix.mulVec, dotProduct]
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_forall g

/-! ### 3. Aggregate Flexibility Set and Affine Transformations -/

/-- Aggregate flexibility set as the Minkowski sum `∑ i, U i`. -/
def aggregateSet {ι E : Type*} [Fintype ι] [AddCommMonoid E] (U : ι → Set E) : Set E :=
  ∑ i : ι, U i

lemma aggregateSet_def {ι E : Type*} [Fintype ι] [AddCommMonoid E] (U : ι → Set E) :
    aggregateSet U = ∑ i : ι, U i := by rfl

@[simp, grind =] theorem mem_aggregateSet_iff {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    {U : ι → Set E} {u : E} :
    u ∈ aggregateSet U ↔ ∃ v : ι → E, (∀ i, v i ∈ U i) ∧ ∑ i, v i = u := by
  simpa [aggregateSet_def] using Set.mem_fintype_sum U u

@[simp] theorem aggregateSet_nonempty_iff {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    {U : ι → Set E} : (aggregateSet U).Nonempty ↔ ∀ i, (U i).Nonempty := by
  constructor
  · rintro ⟨u, hu⟩ i; obtain ⟨v, hv, -⟩ := mem_aggregateSet_iff.mp hu; exact ⟨v i, hv i⟩
  · intro hne; choose v hv using hne; exact ⟨∑ i, v i, mem_aggregateSet_iff.mpr ⟨v, hv, rfl⟩⟩

/-- Monotonicity of `aggregateSet`. -/
theorem aggregateSet_mono {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    {U V : ι → Set E} (hUV : ∀ i, U i ⊆ V i) : aggregateSet U ⊆ aggregateSet V := by
  rw [aggregateSet_def, aggregateSet_def]
  exact Set.finsetSum_subset_finsetSum Finset.univ U V fun i _ ↦ hUV i

/-- The Minkowski sum of convex sets is convex. -/
theorem convex_aggregateSet {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    {U : ι → Set E} (hU : ∀ i, Convex ℝ (U i)) : Convex ℝ (aggregateSet U) := by
  rw [aggregateSet_def]; exact convex_sum U fun i _ ↦ hU i

/-- The Minkowski sum of compact sets is compact. -/
theorem isCompact_aggregateSet {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {U : ι → Set E} (hU : ∀ i, IsCompact (U i)) :
    IsCompact (aggregateSet U) := by
  rw [aggregateSet_def]; classical
  exact Finset.induction_on (motive := fun s ↦ IsCompact (∑ i ∈ s, U i)) Finset.univ (by simp)
    fun i s hi ih ↦ by rw [Finset.sum_insert hi]; exact (hU i).add ih

/-- Affine transformation `c + A S = {c + A *ᵥ x | x ∈ S}`. -/
def affineImage {n m : Type*} [Fintype m] (c : n → ℝ) (A : Matrix n m ℝ)
    (S : Set (m → ℝ)) : Set (n → ℝ) := (fun x ↦ c + A *ᵥ x) '' S

lemma affineImage_def {n m : Type*} [Fintype m] (c : n → ℝ) (A : Matrix n m ℝ)
    (S : Set (m → ℝ)) : affineImage c A S = (fun x ↦ c + A *ᵥ x) '' S := by rfl

@[simp, grind =] theorem mem_affineImage_iff {n m : Type*} [Fintype m] {c : n → ℝ}
    {A : Matrix n m ℝ} {S : Set (m → ℝ)} {y : n → ℝ} :
    y ∈ affineImage c A S ↔ ∃ x ∈ S, c + A *ᵥ x = y := by rw [affineImage_def]; rfl

/-- `affineImage c A (matrixPolyhedron G g)` equals `Matrix.affineMatrixPolyhedron G g A c`. -/
theorem affineImage_matrixPolyhedron {l m n : Type*} [Fintype m] (G : Matrix l m ℝ) (g : l → ℝ)
    (c : n → ℝ) (A : Matrix n m ℝ) :
    affineImage c A (Matrix.matrixPolyhedron G g) = Matrix.affineMatrixPolyhedron G g A c := by
  ext y; simp [add_comm]

@[simp] theorem affineImage_zero_one {m : Type*} [Fintype m] [DecidableEq m] (S : Set (m → ℝ)) :
    affineImage 0 (1 : Matrix m m ℝ) S = S := by ext y; simp

/-- Scalar-multiple linear image equals pointwise set scaling. -/
theorem affineImage_zero_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    (α : ℝ) (S : Set (m → ℝ)) : affineImage 0 (α • (1 : Matrix m m ℝ)) S = α • S := by
  ext y; simp [Matrix.smul_mulVec, Matrix.one_mulVec, Set.mem_smul_set]

/-- Translation and scaling `affineImage c (α • 1) S` equals `c +ᵥ (α • S)`. -/
theorem affineImage_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    (c : m → ℝ) (α : ℝ) (S : Set (m → ℝ)) :
    affineImage c (α • (1 : Matrix m m ℝ)) S = c +ᵥ (α • S) := by
  ext y
  simp only [mem_affineImage_iff, Matrix.smul_mulVec, Matrix.one_mulVec, Set.mem_vadd_set,
    Set.mem_smul_set, vadd_eq_add]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨α • x, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩

/-- Composition of affine images. -/
theorem affineImage_comp {n m k : Type*} [Fintype m] [Fintype k]
    (c₂ : n → ℝ) (A₂ : Matrix n k ℝ) (c₁ : k → ℝ) (A₁ : Matrix k m ℝ) (S : Set (m → ℝ)) :
    affineImage c₂ A₂ (affineImage c₁ A₁ S) = affineImage (c₂ + A₂ *ᵥ c₁) (A₂ * A₁) S := by
  ext y; simp only [mem_affineImage_iff]; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c₁ + A₁ *ᵥ x, ⟨x, hx, rfl⟩,
      by rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]⟩

/-- Monotonicity of `affineImage`. -/
theorem affineImage_mono {n m : Type*} [Fintype m] (c : n → ℝ) (A : Matrix n m ℝ)
    {S₁ S₂ : Set (m → ℝ)} (h : S₁ ⊆ S₂) : affineImage c A S₁ ⊆ affineImage c A S₂ := by
  rw [affineImage_def, affineImage_def]; exact Set.image_mono h

@[simp] theorem affineImage_nonempty_iff {n m : Type*} [Fintype m] {c : n → ℝ}
    {A : Matrix n m ℝ} {S : Set (m → ℝ)} : (affineImage c A S).Nonempty ↔ S.Nonempty := by
  rw [affineImage_def]; exact Set.image_nonempty

/-- Affine images of convex sets are convex. -/
theorem convex_affineImage {n m : Type*} [Fintype m] (c : n → ℝ) (A : Matrix n m ℝ)
    {S : Set (m → ℝ)} (hS : Convex ℝ S) : Convex ℝ (affineImage c A S) := by
  let f : (m → ℝ) →ᵃ[ℝ] (n → ℝ) := A.mulVecLin.toAffineMap + AffineMap.const ℝ (m → ℝ) c
  have hf : (fun x : m → ℝ ↦ c + A *ᵥ x) = f := by ext x i; simp [f, add_comm]
  rw [affineImage_def, hf]; exact hS.affine_image f

/-- Affine images of compact sets are compact. -/
theorem isCompact_affineImage {n m : Type*} [Fintype m] (c : n → ℝ) (A : Matrix n m ℝ)
    {S : Set (m → ℝ)} (hS : IsCompact S) : IsCompact (affineImage c A S) := by
  rw [affineImage_def]
  refine hS.image (continuous_pi fun i ↦ continuous_const.add ?_)
  change Continuous fun x : m → ℝ ↦ ∑ j : m, A i j * x j; fun_prop

/-- Minkowski sum of affine images with common linear part `A`. -/
theorem affineImage_sum_aggregateSet {ι n m : Type*} [Fintype ι] [Fintype m]
    (c : ι → n → ℝ) (A : Matrix n m ℝ) (U : ι → Set (m → ℝ)) :
    affineImage (∑ i, c i) A (aggregateSet U) =
      aggregateSet fun i ↦ affineImage (c i) A (U i) := by
  ext y; simp only [mem_affineImage_iff, mem_aggregateSet_iff]; constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨fun i ↦ c i + A *ᵥ v i, fun i ↦ ⟨v i, hv i, rfl⟩,
      by simp [Finset.sum_add_distrib, Matrix.mulVec_sum]⟩
  · rintro ⟨w, hw, rfl⟩; choose v hv hveq using fun i ↦ hw i
    refine ⟨∑ i, v i, ⟨v, hv, rfl⟩, ?_⟩
    rw [Matrix.mulVec_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hveq i

/-! ### 4. Base Set, Trivial Outer Bound, Exactness, and Structure Preservation -/

/-- Arithmetic average `(1 / N) • ∑ i, v i` of an `N`-indexed family. -/
noncomputable def avgVec {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin N → E) : E := (N : ℝ)⁻¹ • ∑ i : Fin N, v i

lemma avgVec_def {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] (v : Fin N → E) :
    avgVec v = (N : ℝ)⁻¹ • ∑ i : Fin N, v i := by rfl

@[simp, grind =] lemma avgVec_apply {N : ℕ} {l : Type*} (v : Fin N → l → ℝ) (j : l) :
    avgVec v j = (N : ℝ)⁻¹ * ∑ i : Fin N, v i j := by
  simp [avgVec_def, Finset.sum_apply, smul_eq_mul]

/-- The average of a constant `N`-family (`0 < N`) equals that constant. -/
lemma avgVec_const {N : ℕ} (hN : 0 < N) {E : Type*} [AddCommMonoid E] [Module ℝ E] (x : E) :
    avgVec (fun _ : Fin N ↦ x) = x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [avgVec_def, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hN0, one_smul]

/-- Base polytope `U₀ = {u | H u ≤ h₀}` defined from `h₀ = avgVec h`. -/
noncomputable def basePolyhedron {N : ℕ} {l n : Type*} [Fintype n] (H : Matrix l n ℝ)
    (h : Fin N → l → ℝ) : Set (n → ℝ) := Matrix.matrixPolyhedron H (avgVec h)

lemma basePolyhedron_def {N : ℕ} {l n : Type*} [Fintype n] (H : Matrix l n ℝ)
    (h : Fin N → l → ℝ) : basePolyhedron H h = Matrix.matrixPolyhedron H (avgVec h) := by rfl

@[simp, grind =] lemma mem_basePolyhedron_iff {N : ℕ} {l n : Type*} [Fintype n]
    {H : Matrix l n ℝ} {h : Fin N → l → ℝ} {u : n → ℝ} :
    u ∈ basePolyhedron H h ↔ H *ᵥ u ≤ avgVec h := by
  rw [basePolyhedron_def, Matrix.mem_matrixPolyhedron_iff]

/-- The base polytope built from averaged battery parameters is a generalized battery set. -/
lemma basePolyhedron_batteryMatrix {N T : ℕ} (δ : ℝ) (uMin uMax xMin xMax : Fin N → Fin T → ℝ) :
    basePolyhedron (batteryMatrix T δ) (fun i ↦ batteryRHS (uMin i) (uMax i) (xMin i) (xMax i)) =
      generalizedBatterySet δ (avgVec uMin) (avgVec uMax) (avgVec xMin) (avgVec xMax) := by
  rw [basePolyhedron_def, generalizedBatterySet_def, avgVec_def, batteryRHS_sum, batteryRHS_smul]
  rfl

/-- **Trivial outer bound** (`U ⊆ N • U₀`): for `0 < N`, the Minkowski sum of H-polyhedra
`{u | H u ≤ h_i}` is contained in `N • U₀`. -/
theorem aggregateSet_matrixPolyhedron_subset_nsmul {N : ℕ} (hN : 0 < N)
    {l n : Type*} [Fintype n] (H : Matrix l n ℝ) (h : Fin N → l → ℝ) :
    aggregateSet (fun i ↦ Matrix.matrixPolyhedron H (h i)) ⊆ (N : ℝ) • basePolyhedron H h := by
  intro u hu; obtain ⟨v, hv, rfl⟩ := mem_aggregateSet_iff.mp hu
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨(N : ℝ)⁻¹ • ∑ i, v i, mem_basePolyhedron_iff.mpr fun r ↦ ?_,
    by simp [smul_smul, mul_inv_cancel₀ hN0]⟩
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, avgVec_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
  rw [Matrix.mulVec_sum, Finset.sum_apply]
  exact Finset.sum_le_sum fun i _ ↦ hv i r

/-- **Trivial outer bound for generalized battery sets** (`U ⊆ N • U₀`). -/
theorem aggregateSet_generalizedBatterySet_subset_nsmul {N T : ℕ} (hN : 0 < N) (δ : ℝ)
    (uMin uMax xMin xMax : Fin N → Fin T → ℝ) :
    aggregateSet (fun i ↦ generalizedBatterySet δ (uMin i) (uMax i) (xMin i) (xMax i)) ⊆
      (N : ℝ) • generalizedBatterySet δ (avgVec uMin) (avgVec uMax)
        (avgVec xMin) (avgVec xMax) := by
  rw [← basePolyhedron_batteryMatrix]; simp_rw [generalizedBatterySet_def]
  exact aggregateSet_matrixPolyhedron_subset_nsmul hN (batteryMatrix T δ)
    (fun i ↦ batteryRHS (uMin i) (uMax i) (xMin i) (xMax i))

/-- Reverse inclusion `N • S ⊆ ∑ i : Fin N, S` for any set `S`. -/
theorem nsmul_subset_aggregateSet_const {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (S : Set E) : (N : ℝ) • S ⊆ aggregateSet (fun _ : Fin N ↦ S) := by
  rintro _ ⟨s, hs, rfl⟩
  exact mem_aggregateSet_iff.mpr ⟨fun _ ↦ s, fun _ ↦ hs,
    by rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]⟩

/-- **Identical-set exactness**: for `0 < N` and any convex set `S`, `∑ i : Fin N, S = N • S`. -/
theorem aggregateSet_const_eq_nsmul_of_convex {N : ℕ} (hN : 0 < N) {E : Type*}
    [AddCommGroup E] [Module ℝ E] {S : Set E} (hS : Convex ℝ S) :
    aggregateSet (fun _ : Fin N ↦ S) = (N : ℝ) • S := by
  refine Set.Subset.antisymm ?_ (nsmul_subset_aggregateSet_const S)
  intro u hu; obtain ⟨v, hv, rfl⟩ := mem_aggregateSet_iff.mp hu
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨(N : ℝ)⁻¹ • ∑ i, v i, ?_, by simp [smul_smul, mul_inv_cancel₀ hN0]⟩
  rw [Finset.smul_sum]
  exact hS.sum_mem (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg N))
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hN0])
    fun i _ ↦ hv i

/-- **Identical-EV exactness for H-polyhedra**: when `h i = h₀` for all `i` and `0 < N`,
`U = N • U₀`. -/
theorem aggregateSet_matrixPolyhedron_eq_nsmul_basePolyhedron_of_eq {N : ℕ} (hN : 0 < N)
    {l n : Type*} [Fintype n] (H : Matrix l n ℝ) {h : Fin N → l → ℝ} {h₀ : l → ℝ}
    (heq : ∀ i, h i = h₀) :
    aggregateSet (fun i ↦ Matrix.matrixPolyhedron H (h i)) = (N : ℝ) • basePolyhedron H h := by
  rw [basePolyhedron_def, show h = fun _ ↦ h₀ from funext heq, avgVec_const hN]
  exact aggregateSet_const_eq_nsmul_of_convex hN (Matrix.convex_matrixPolyhedron H h₀)

/-- **Identical-EV exactness for generalized battery models**: when all EV parameters match and
`0 < N`, `U = N • U₀`. -/
theorem aggregateSet_generalizedBatterySet_eq_nsmul_of_eq {N T : ℕ} (hN : 0 < N) (δ : ℝ)
    {uMin uMax xMin xMax : Fin N → Fin T → ℝ} {uMin₀ uMax₀ xMin₀ xMax₀ : Fin T → ℝ}
    (huMin : ∀ i, uMin i = uMin₀) (huMax : ∀ i, uMax i = uMax₀)
    (hxMin : ∀ i, xMin i = xMin₀) (hxMax : ∀ i, xMax i = xMax₀) :
    aggregateSet (fun i ↦ generalizedBatterySet δ (uMin i) (uMax i) (xMin i) (xMax i)) =
      (N : ℝ) • generalizedBatterySet δ (avgVec uMin) (avgVec uMax)
        (avgVec xMin) (avgVec xMax) := by
  rw [← basePolyhedron_batteryMatrix]; simp_rw [generalizedBatterySet_def]
  exact aggregateSet_matrixPolyhedron_eq_nsmul_basePolyhedron_of_eq hN (batteryMatrix T δ)
    fun i ↦ by rw [huMin i, huMax i, hxMin i, hxMax i]

/-- Structure-preserving predicate: `P ⊆ ℝ^T` is structure preserving iff
`P = {u | batteryMatrix T δ *ᵥ u ≤ h'}` for some `h' : Fin 4 × Fin T → ℝ`. -/
def IsStructurePreserving {T : ℕ} (δ : ℝ) (P : Set (Fin T → ℝ)) : Prop :=
  ∃ h' : Fin 4 × Fin T → ℝ, P = Matrix.matrixPolyhedron (batteryMatrix T δ) h'

@[simp, grind =] lemma isStructurePreserving_iff {T : ℕ} {δ : ℝ} {P : Set (Fin T → ℝ)} :
    IsStructurePreserving δ P ↔
      ∃ h' : Fin 4 × Fin T → ℝ, P = Matrix.matrixPolyhedron (batteryMatrix T δ) h' := by rfl

/-- Every generalized battery set is structure preserving. -/
theorem isStructurePreserving_generalizedBatterySet {T : ℕ} (δ : ℝ)
    (uMin uMax xMin xMax : Fin T → ℝ) :
    IsStructurePreserving δ (generalizedBatterySet δ uMin uMax xMin xMax) :=
  ⟨batteryRHS uMin uMax xMin xMax, generalizedBatterySet_def δ uMin uMax xMin xMax⟩

/-- Translation and positive dilation of an H-polyhedron:
`pBar + α • {u | H u ≤ h₀} = {u | H u ≤ α • h₀ + H *ᵥ pBar}` for `α > 0`. -/
theorem affineImage_homothety_matrixPolyhedron {l n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix l n ℝ) (h₀ : l → ℝ) (pBar : n → ℝ) {α : ℝ} (hα : 0 < α) :
    affineImage pBar (α • (1 : Matrix n n ℝ)) (Matrix.matrixPolyhedron H h₀) =
      Matrix.matrixPolyhedron H (α • h₀ + H *ᵥ pBar) := by
  ext v
  simp only [mem_affineImage_iff, Matrix.mem_matrixPolyhedron_iff, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.le_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨u, hu, rfl⟩ i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm]
    gcongr; exact hu i
  · intro hv
    refine ⟨α⁻¹ • (v - pBar), fun i ↦ ?_,
      by rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul, add_sub_cancel]⟩
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      inv_mul_le_iff₀ hα]
    linarith [hv i]

/-- Translation and positive scaling (`α > 0`) of an H-polyhedron with `batteryMatrix T δ`
is structure preserving. -/
theorem isStructurePreserving_homothety_matrixPolyhedron {T : ℕ} (δ : ℝ)
    (h₀ : Fin 4 × Fin T → ℝ) (pBar : Fin T → ℝ) {α : ℝ} (hα : 0 < α) :
    IsStructurePreserving δ (affineImage pBar (α • (1 : Matrix (Fin T) (Fin T) ℝ))
      (Matrix.matrixPolyhedron (batteryMatrix T δ) h₀)) :=
  ⟨α • h₀ + batteryMatrix T δ *ᵥ pBar,
    affineImage_homothety_matrixPolyhedron (batteryMatrix T δ) h₀ pBar hα⟩

/-- Explicit generalized-battery parameters under translation and positive scaling (`α > 0`). -/
theorem affineImage_homothety_generalizedBatterySet {T : ℕ} (δ : ℝ)
    (uMin uMax xMin xMax pBar : Fin T → ℝ) {α : ℝ} (hα : 0 < α) :
    affineImage pBar (α • (1 : Matrix (Fin T) (Fin T) ℝ))
        (generalizedBatterySet δ uMin uMax xMin xMax) =
      generalizedBatterySet δ (α • uMin + pBar) (α • uMax + pBar)
        (α • xMin + energyDynamicsMatrix T δ *ᵥ pBar)
        (α • xMax + energyDynamicsMatrix T δ *ᵥ pBar) := by
  rw [generalizedBatterySet_def, affineImage_homothety_matrixPolyhedron _ _ _ hα,
    generalizedBatterySet_def]
  congr 1; ext ⟨b, t⟩; fin_cases b <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Positive homothety of a generalized battery set is structure preserving. -/
theorem isStructurePreserving_homothety_generalizedBatterySet {T : ℕ} (δ : ℝ)
    (uMin uMax xMin xMax pBar : Fin T → ℝ) {α : ℝ} (hα : 0 < α) :
    IsStructurePreserving δ (affineImage pBar (α • (1 : Matrix (Fin T) (Fin T) ℝ))
      (generalizedBatterySet δ uMin uMax xMin xMax)) := by
  rw [affineImage_homothety_generalizedBatterySet δ uMin uMax xMin xMax pBar hα]
  exact isStructurePreserving_generalizedBatterySet δ _ _ _ _

/-- Not every affine image of a generalized battery set is structure preserving: on `ℝ²` (`T = 2`,
`δ = 1`), the diagonal image of `[0, 1]²` is not cut out by `batteryMatrix 2 1`. -/
theorem exists_affineImage_not_isStructurePreserving :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (U₀ : Set (Fin 2 → ℝ)),
      IsStructurePreserving 1 U₀ ∧ ¬ IsStructurePreserving 1 (affineImage 0 P U₀) := by
  let U₀ : Set (Fin 2 → ℝ) :=
    generalizedBatterySet 1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 2)
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  refine ⟨P, U₀, isStructurePreserving_generalizedBatterySet 1 _ _ _ _, ?_⟩
  rintro ⟨h', hh'⟩
  have h00_mem : (0 : Fin 2 → ℝ) ∈ affineImage 0 P U₀ :=
    mem_affineImage_iff.mpr ⟨0, mem_generalizedBatterySet_iff.mpr (by simp [Pi.le_def]),
      by ext i; simp [P]⟩
  have h11_mem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ affineImage 0 P U₀ := by
    refine mem_affineImage_iff.mpr ⟨fun i ↦ if i = 0 then 1 else 0,
      mem_generalizedBatterySet_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩,
      by ext i; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct]⟩ <;>
    · intro i; fin_cases i <;>
        simp only [energyDynamicsMatrix_mulVec_apply, Finset.sum_filter, Fin.sum_univ_two] <;>
        norm_num
  have h10 : (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) ∈ affineImage 0 P U₀ := by
    rw [hh']; intro ⟨b, t⟩
    have ha := (hh' ▸ h00_mem) (b, t); have hb := (hh' ▸ h11_mem) (b, t)
    fin_cases b <;> fin_cases t <;>
      simp only [batteryMatrix_def, energyDynamicsMatrix_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Pi.zero_apply, Matrix.one_apply] at ha hb ⊢ <;>
      norm_num at ha hb ⊢ <;> linarith
  obtain ⟨u, _, hu⟩ := mem_affineImage_iff.mp h10
  have h0 := congrFun hu 0; have h1 := congrFun hu 1
  simp [P, Matrix.mulVec, dotProduct] at h0 h1; linarith

end Papers.arxiv_2207_07067
