module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Zanetti, Jacek Gondzio, "An
   Interior-Point-Inspired algorithm for Linear Programs arising in Discrete Optimal Transport",
   arXiv:2206.11009 (v2), https://arxiv.org/abs/2206.11009, DOI:
   https://doi.org/10.1287/ijoc.2022.0184. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.BipartiteCoupling
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.MeasureTheory.OptimalTransport.Finite.TransportMatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

/-!
# Kantorovich Discrete Optimal Transport and Linear Programming Formulation

This module formalizes under standard Lean axioms the discrete Kantorovich optimal transport
formulation, its standard-form linear programming representation via Kronecker products and
column-stacking vectorization, its bipartite incidence-matrix counterpart, the rank deficiency by
one of the constraint matrix, and the two-dimensional pixel grid cost metrics and relative
Wasserstein error used for benchmark problems in `arXiv:2206.11009v2`.

## Main declarations

- `Papers.arxiv_2206_11009.onesVec`, `Papers.arxiv_2206_11009.mulVec_onesVec`,
  `Papers.arxiv_2206_11009.transpose_mulVec_onesVec`.
- `Papers.arxiv_2206_11009.couplingRegion`,
  `Papers.arxiv_2206_11009.couplingRegion_nonempty_iff`,
  `Papers.arxiv_2206_11009.convex_couplingRegion`,
  `Papers.arxiv_2206_11009.isClosed_couplingRegion`,
  `Papers.arxiv_2206_11009.isCompact_couplingRegion`,
  `Papers.arxiv_2206_11009.mem_couplingRegion_iff_mem_realPlans`,
  `Papers.arxiv_2206_11009.mem_couplingRegion_iff_isEdgeSupportedCoupling`.
- `Papers.arxiv_2206_11009.otObjective`, `Papers.arxiv_2206_11009.IsOptimalCoupling`,
  `Papers.arxiv_2206_11009.exists_isOptimalCoupling`, `Papers.arxiv_2206_11009.otOptimalCost`,
  `Papers.arxiv_2206_11009.wassersteinDist`.
- `Papers.arxiv_2206_11009.otMatrixA1`, `Papers.arxiv_2206_11009.otMatrixA2`,
  `Papers.arxiv_2206_11009.otConstraintMatrix`, `Papers.arxiv_2206_11009.otIncidenceMatrix`,
  `Papers.arxiv_2206_11009.otRhsVec`,
  `Papers.arxiv_2206_11009.mem_couplingRegion_iff_isPrimalFeasible`,
  `Papers.arxiv_2206_11009.isOptimalCoupling_iff_isPrimalOptimal`,
  `Papers.arxiv_2206_11009.ker_transpose_otConstraintMatrix_mulVecLin`,
  `Papers.arxiv_2206_11009.finrank_ker_transpose_otConstraintMatrix_mulVecLin`,
  `Papers.arxiv_2206_11009.rank_otConstraintMatrix_add_one`,
  `Papers.arxiv_2206_11009.rank_otConstraintMatrix`.
- `Papers.arxiv_2206_11009.gridCostL1`, `Papers.arxiv_2206_11009.gridCostL2`,
  `Papers.arxiv_2206_11009.gridCostLInf`, `Papers.arxiv_2206_11009.PixelGrid`,
  `Papers.arxiv_2206_11009.pixelCoords`, `Papers.arxiv_2206_11009.card_pixelGrid`,
  `Papers.arxiv_2206_11009.card_pixelGrid_constraints`,
  `Papers.arxiv_2206_11009.card_pixelGrid_vars`,
  `Papers.arxiv_2206_11009.rank_otConstraintMatrix_pixelGrid`,
  `Papers.arxiv_2206_11009.relWassersteinError`,
  `Papers.arxiv_2206_11009.exists_optimal_coupling_and_rank_fin_two`.

## Source correspondence

`main.tex` (`arXiv:2206.11009v2`):
- Section 1.1 (`Notation`, line 106): `Matrix.vec` and `onesVec` ($\mathbf{e}_k$).
- Section 2 (`From optimal transport to optimization`, Equations (1)–(3), lines 118–136):
  `couplingRegion` ($U(\mathbf{a},\mathbf{b})$), `otObjective`, `IsOptimalCoupling`,
  `otOptimalCost`, and `wassersteinDist` ($W_q(\mathbf{a},\mathbf{b})$).
- Section 2.1 (`Kantorovich linear program`, Equations (4)–(5), lines 142–180):
  `otMatrixA1` ($\mathbf{e}_n^T \otimes I_m$), `otMatrixA2` ($I_n \otimes \mathbf{e}_m^T$),
  `otConstraintMatrix` ($A$), `otRhsVec` ($\mathbf{f}$), matrix-free operator identities, standard
  LP equivalence, and rank deficiency by $1$ of $A$.
- Section 2.2 (`Graph formulation`, Equation (6), lines 184–190): `otIncidenceMatrix` and flow
  conservation equivalence `otIncidenceMatrix_mulVec_vec_eq_iff`.
- Section 5.1 (`DOTmark test set`, Table 1, lines 546–571): `PixelGrid`, `pixelCoords`,
  `gridCostL1`, `gridCostL2`, `gridCostLInf`, linear diameter bounds, and problem dimensions.
- Section 5.3 (`Results`, Remark 4, lines 598–603): `relWassersteinError`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2206_11009

/-! ### All-ones vector and row/column sum identities -/

section OnesVec

/-- The real vector of all ones indexed by `k`. -/
def onesVec (k : Type*) : k → ℝ := fun _ ↦ 1

theorem onesVec_def (k : Type*) : onesVec k = fun _ ↦ 1 := rfl
@[simp, grind =] theorem onesVec_apply {k : Type*} (i : k) : onesVec k i = 1 := rfl

/-- Taking the dot product with `onesVec k` on the right sums the entries of `v`. -/
theorem dotProduct_onesVec {k : Type*} [Fintype k] (v : k → ℝ) :
    v ⬝ᵥ onesVec k = ∑ i, v i := by simp [dotProduct]

/-- Taking the dot product with `onesVec k` on the left sums the entries of `v`. -/
theorem onesVec_dotProduct {k : Type*} [Fintype k] (v : k → ℝ) :
    onesVec k ⬝ᵥ v = ∑ i, v i := by simp [dotProduct]

/-- Multiplying a matrix on the right by `onesVec κ` computes its row sums. -/
theorem mulVec_onesVec {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) (i : ι) :
    (M *ᵥ onesVec κ) i = ∑ j, M i j := by simp [Matrix.mulVec, dotProduct]

/-- Multiplying the transpose of a matrix on the right by `onesVec ι` computes its column sums. -/
theorem transpose_mulVec_onesVec {ι κ : Type*} [Fintype ι] (M : Matrix ι κ ℝ) (j : κ) :
    (Mᵀ *ᵥ onesVec ι) j = ∑ i, M i j := by simp [Matrix.mulVec, dotProduct]

end OnesVec

/-! ### Kantorovich coupling polytope -/

section CouplingRegion

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The Kantorovich feasible coupling region consisting of entrywise nonnegative matrices `P`
with row sums `a` and column sums `b`. -/
def couplingRegion (a : ι → ℝ) (b : κ → ℝ) : Set (Matrix ι κ ℝ) :=
  {P | (∀ i j, 0 ≤ P i j) ∧ P *ᵥ onesVec κ = a ∧ Pᵀ *ᵥ onesVec ι = b}

theorem couplingRegion_def (a : ι → ℝ) (b : κ → ℝ) :
    couplingRegion a b =
      {P | (∀ i j, 0 ≤ P i j) ∧ P *ᵥ onesVec κ = a ∧ Pᵀ *ᵥ onesVec ι = b} := rfl

@[simp, grind =] theorem mem_couplingRegion_iff {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ} :
    P ∈ couplingRegion a b ↔
      (∀ i j, 0 ≤ P i j) ∧ P *ᵥ onesVec κ = a ∧ Pᵀ *ᵥ onesVec ι = b := Iff.rfl

/-- Entrywise characterization of `P ∈ couplingRegion a b` via nonnegativity and row/column sums. -/
theorem mem_couplingRegion_iff_sum {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ} :
    P ∈ couplingRegion a b ↔
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = a i) ∧ (∀ j, ∑ i, P i j = b j) := by
  rw [mem_couplingRegion_iff]
  refine and_congr_right' (and_congr ?_ ?_)
  · rw [funext_iff]; exact forall_congr' fun i ↦ by rw [mulVec_onesVec]
  · rw [funext_iff]; exact forall_congr' fun j ↦ by rw [transpose_mulVec_onesVec]

/-- Every entry of a feasible coupling matrix is nonnegative. -/
theorem nonneg_of_mem_couplingRegion {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ couplingRegion a b) (i : ι) (j : κ) : 0 ≤ P i j := hP.1 i j

/-- A feasible coupling matrix satisfies `P *ᵥ onesVec κ = a`. -/
theorem mulVec_onesVec_of_mem_couplingRegion {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ couplingRegion a b) : P *ᵥ onesVec κ = a := hP.2.1

/-- A feasible coupling matrix satisfies `Pᵀ *ᵥ onesVec ι = b`. -/
theorem transpose_mulVec_onesVec_of_mem_couplingRegion {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ couplingRegion a b) : Pᵀ *ᵥ onesVec ι = b := hP.2.2

/-- Each row `i` of a feasible coupling matrix sums to `a i`. -/
theorem row_sum_of_mem_couplingRegion {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ couplingRegion a b) (i : ι) : ∑ j, P i j = a i :=
  (mem_couplingRegion_iff_sum.mp hP).2.1 i

/-- Each column `j` of a feasible coupling matrix sums to `b j`. -/
theorem col_sum_of_mem_couplingRegion {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ couplingRegion a b) (j : κ) : ∑ i, P i j = b j :=
  (mem_couplingRegion_iff_sum.mp hP).2.2 j

/-- Existence of a feasible coupling forces every source marginal entry `a i` to be nonnegative. -/
theorem nonneg_left_of_mem_couplingRegion {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ couplingRegion a b) (i : ι) : 0 ≤ a i := by
  rw [← row_sum_of_mem_couplingRegion hP i]; exact Finset.sum_nonneg fun j _ ↦ hP.1 i j

/-- Existence of a feasible coupling forces every target marginal entry `b j` to be nonnegative. -/
theorem nonneg_right_of_mem_couplingRegion {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ couplingRegion a b) (j : κ) : 0 ≤ b j := by
  rw [← col_sum_of_mem_couplingRegion hP j]; exact Finset.sum_nonneg fun i _ ↦ hP.1 i j

/-- Every entry `P i j` of a feasible coupling matrix is bounded above by the row mass `a i`. -/
theorem apply_le_left_of_mem_couplingRegion {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ couplingRegion a b) (i : ι) (j : κ) : P i j ≤ a i := by
  rw [← row_sum_of_mem_couplingRegion hP i]
  exact Finset.single_le_sum (fun k _ ↦ hP.1 i k) (Finset.mem_univ j)

/-- Every entry `P i j` of a feasible coupling matrix is bounded above by the column mass `b j`. -/
theorem apply_le_right_of_mem_couplingRegion {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ couplingRegion a b) (i : ι) (j : κ) : P i j ≤ b j := by
  rw [← col_sum_of_mem_couplingRegion hP j]
  exact Finset.single_le_sum (fun k _ ↦ hP.1 k j) (Finset.mem_univ i)

/-- Existence of a feasible coupling enforces total mass balance `∑ i, a i = ∑ j, b j`. -/
theorem sum_left_eq_sum_right_of_mem_couplingRegion {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ couplingRegion a b) : ∑ i, a i = ∑ j, b j := by
  calc
    ∑ i, a i = ∑ i, ∑ j, P i j :=
      Finset.sum_congr rfl fun i _ ↦ (row_sum_of_mem_couplingRegion hP i).symm
    _ = ∑ j, ∑ i, P i j := Finset.sum_comm
    _ = ∑ j, b j := Finset.sum_congr rfl fun j _ ↦ col_sum_of_mem_couplingRegion hP j

/-- Exact feasibility characterization for discrete Kantorovich optimal transport: `couplingRegion`
is nonempty if and only if both marginals are entrywise nonnegative and have equal total mass. -/
theorem couplingRegion_nonempty_iff {a : ι → ℝ} {b : κ → ℝ} :
    (couplingRegion a b).Nonempty ↔
      (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧ ∑ i, a i = ∑ j, b j := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨nonneg_left_of_mem_couplingRegion hP, nonneg_right_of_mem_couplingRegion hP,
      sum_left_eq_sum_right_of_mem_couplingRegion hP⟩
  · rintro ⟨ha, hb, hsum⟩
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ ha i) with hs0 | hspos
    · have ha0 : ∀ i, a i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ ha k)).mp hs0.symm i (Finset.mem_univ i)
      have hb0 : ∀ j, b j = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hb k)).mp
          (hsum.symm.trans hs0.symm) j (Finset.mem_univ j)
      exact ⟨0, mem_couplingRegion_iff_sum.mpr
        ⟨fun _ _ ↦ le_rfl, fun i ↦ by simp [ha0 i], fun j ↦ by simp [hb0 j]⟩⟩
    · set s := ∑ i, a i
      refine ⟨s⁻¹ • Matrix.of fun i j ↦ a i * b j, mem_couplingRegion_iff_sum.mpr
        ⟨fun i j ↦ mul_nonneg (inv_nonneg.mpr hspos.le) (mul_nonneg (ha i) (hb j)),
          fun i ↦ ?_, fun j ↦ ?_⟩⟩
      · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Finset.mul_sum, ← hsum]
        change s⁻¹ * (a i * s) = a i
        rw [← mul_assoc, mul_comm s⁻¹ (a i), mul_assoc, inv_mul_cancel₀ hspos.ne', mul_one]
      · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Finset.mul_sum,
          ← Finset.sum_mul]
        change s⁻¹ * (s * b j) = b j
        rw [← mul_assoc, inv_mul_cancel₀ hspos.ne', one_mul]

/-- The Kantorovich coupling region `couplingRegion a b` is convex over `ℝ`. -/
theorem convex_couplingRegion (a : ι → ℝ) (b : κ → ℝ) : Convex ℝ (couplingRegion a b) := by
  intro P hP Q hQ u v hu hv huv
  rw [mem_couplingRegion_iff] at hP hQ ⊢
  refine ⟨fun i j ↦ add_nonneg (mul_nonneg hu (hP.1 i j)) (mul_nonneg hv (hQ.1 i j)), ?_, ?_⟩
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hP.2.1, hQ.2.1, ← add_smul, huv,
      one_smul]
  · rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, hP.2.2, hQ.2.2, ← add_smul, huv, one_smul]

/-- The Kantorovich coupling region `couplingRegion a b` is closed in `Matrix ι κ ℝ`. -/
theorem isClosed_couplingRegion (a : ι → ℝ) (b : κ → ℝ) : IsClosed (couplingRegion a b) := by
  have heq : couplingRegion a b =
      (⋂ i : ι, ⋂ j : κ, {P : Matrix ι κ ℝ | 0 ≤ P i j}) ∩
      (⋂ i : ι, {P : Matrix ι κ ℝ | ∑ j, P i j = a i}) ∩
      (⋂ j : κ, {P : Matrix ι κ ℝ | ∑ i, P i j = b j}) := by
    ext P
    simp only [mem_couplingRegion_iff_sum, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      and_assoc]
  rw [heq]
  refine ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (continuous_id.matrix_elem i j)).inter
    (isClosed_iInter fun i ↦ isClosed_eq
      (continuous_finsetSum _ fun j _ ↦ continuous_id.matrix_elem i j) continuous_const)).inter
    (isClosed_iInter fun j ↦ isClosed_eq
      (continuous_finsetSum _ fun i _ ↦ continuous_id.matrix_elem i j) continuous_const)

/-- The Kantorovich coupling region `couplingRegion a b` is compact in `Matrix ι κ ℝ`. -/
theorem isCompact_couplingRegion (a : ι → ℝ) (b : κ → ℝ) : IsCompact (couplingRegion a b) := by
  let box : Set (ι → κ → ℝ) := Set.pi Set.univ fun i ↦ Set.pi Set.univ fun _ ↦ Set.Icc 0 (a i)
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact IsCompact.of_isClosed_subset (hbox.image continuous_id.matrixOf)
    (isClosed_couplingRegion a b) fun P hP ↦
    ⟨fun i j ↦ P i j, fun i _ j _ ↦ ⟨hP.1 i j, apply_le_left_of_mem_couplingRegion hP i j⟩, rfl⟩

/-- Bridge to `TauCeti.RealPlans`: for probability mass functions `μ` and `ν`, `P` belongs to
`couplingRegion` for their real marginals if and only if its uncurried map is in `RealPlans μ ν`. -/
theorem mem_couplingRegion_iff_mem_realPlans {μ : PMF ι} {ν : PMF κ} (P : Matrix ι κ ℝ) :
    P ∈ couplingRegion (fun i ↦ (μ i).toReal) (fun j ↦ (ν j).toReal) ↔
      (fun q : ι × κ ↦ P q.1 q.2) ∈ TauCeti.RealPlans μ ν := by
  rw [mem_couplingRegion_iff_sum]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun q ↦ h1 q.1 q.2, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun i j ↦ h1 (i, j), h2, h3⟩⟩

/-- Every `TauCeti.TransportMatrix` induces a feasible real matrix in `couplingRegion`. -/
theorem toRealMatrix_mem_couplingRegion {μ : PMF ι} {ν : PMF κ}
    (T : TauCeti.TransportMatrix μ ν) :
    Matrix.of (fun i j ↦ (T i j).toReal) ∈
      couplingRegion (fun i ↦ (μ i).toReal) (fun j ↦ (ν j).toReal) := by
  rw [mem_couplingRegion_iff_mem_realPlans]
  convert T.toRealFun_mem_realPlans using 1
  ext q; simp

/-- Bridge to `TauCeti.IsEdgeSupportedCoupling` over the complete bipartite relation. -/
theorem mem_couplingRegion_iff_isEdgeSupportedCoupling {a : ι → ℝ} {b : κ → ℝ}
    (P : Matrix ι κ ℝ) :
    P ∈ couplingRegion a b ↔ TauCeti.IsEdgeSupportedCoupling (fun _ _ ↦ True) a b P := by
  refine (mem_couplingRegion_iff_sum (P := P)).trans <|
    Iff.trans ?_ (TauCeti.isEdgeSupportedCoupling_iff (fun _ _ ↦ True) a b fun i j ↦ P i j).symm
  simp

end CouplingRegion

/-! ### Discrete optimal transport objective, optimal couplings, and $q$-Wasserstein distance -/

section OptimalTransport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Discrete Kantorovich transport objective `∑ i, ∑ j, C i j * P i j` pairing cost `C` and `P`. -/
def otObjective (C P : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, C i j * P i j

theorem otObjective_def (C P : Matrix ι κ ℝ) : otObjective C P = ∑ i, ∑ j, C i j * P i j := rfl

/-- `otObjective C P` equals the Euclidean dot product `C.vec ⬝ᵥ P.vec` of column vectorizations. -/
theorem otObjective_eq_vec_dotProduct (C P : Matrix ι κ ℝ) : otObjective C P = C.vec ⬝ᵥ P.vec := by
  rw [otObjective_def, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]; rfl

/-- `otObjective C P` equals the Frobenius trace inner product `(Cᵀ * P).trace`. -/
theorem otObjective_eq_trace (C P : Matrix ι κ ℝ) : otObjective C P = (Cᵀ * P).trace := by
  rw [otObjective_eq_vec_dotProduct, Matrix.vec_dotProduct_vec]

@[simp] theorem otObjective_zero_left (P : Matrix ι κ ℝ) : otObjective 0 P = 0 := by
  simp [otObjective_def]
@[simp] theorem otObjective_zero_right (C : Matrix ι κ ℝ) : otObjective C 0 = 0 := by
  simp [otObjective_def]

/-- Additivity of `otObjective` in the cost matrix `C`. -/
theorem otObjective_add_left (C₁ C₂ P : Matrix ι κ ℝ) :
    otObjective (C₁ + C₂) P = otObjective C₁ P + otObjective C₂ P := by
  simp_rw [otObjective_eq_vec_dotProduct, Matrix.vec_add, add_dotProduct]

/-- Additivity of `otObjective` in the coupling matrix `P`. -/
theorem otObjective_add_right (C P₁ P₂ : Matrix ι κ ℝ) :
    otObjective C (P₁ + P₂) = otObjective C P₁ + otObjective C P₂ := by
  simp_rw [otObjective_eq_vec_dotProduct, Matrix.vec_add, dotProduct_add]

/-- Scalar homogeneity of `otObjective` in the cost matrix `C`. -/
theorem otObjective_smul_left (r : ℝ) (C P : Matrix ι κ ℝ) :
    otObjective (r • C) P = r * otObjective C P := by
  simp_rw [otObjective_eq_vec_dotProduct, Matrix.vec_smul, smul_dotProduct, smul_eq_mul]

/-- Scalar homogeneity of `otObjective` in the coupling matrix `P`. -/
theorem otObjective_smul_right (r : ℝ) (C P : Matrix ι κ ℝ) :
    otObjective C (r • P) = r * otObjective C P := by
  simp_rw [otObjective_eq_vec_dotProduct, Matrix.vec_smul, dotProduct_smul, smul_eq_mul]

/-- Entrywise nonnegativity of `C` and `P` implies `0 ≤ otObjective C P`. -/
theorem otObjective_nonneg {C P : Matrix ι κ ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hP : ∀ i j, 0 ≤ P i j) : 0 ≤ otObjective C P :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC i j) (hP i j)

/-- Continuity of the linear objective functional `P ↦ otObjective C P`. -/
theorem continuous_otObjective (C : Matrix ι κ ℝ) : Continuous (otObjective C) :=
  continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_id.matrix_elem i j)

/-- Bridge to `TauCeti.TransportMatrix.cost` for the real matrix of a finite transport plan. -/
theorem otObjective_toRealMatrix_eq_cost {μ : PMF ι} {ν : PMF κ}
    (C : Matrix ι κ ℝ) (T : TauCeti.TransportMatrix μ ν) :
    otObjective C (Matrix.of fun i j ↦ (T i j).toReal) = T.cost (fun q ↦ C q.1 q.2) := by
  rw [otObjective_def, TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, TauCeti.TransportMatrix.toRealFun_apply]

/-- `P` is an optimal Kantorovich coupling for marginals `a`, `b` and cost matrix `C` if `P` lies
in `couplingRegion a b` and minimizes `otObjective C` over `couplingRegion a b`. -/
def IsOptimalCoupling (a : ι → ℝ) (b : κ → ℝ) (C P : Matrix ι κ ℝ) : Prop :=
  P ∈ couplingRegion a b ∧ ∀ Q ∈ couplingRegion a b, otObjective C P ≤ otObjective C Q
theorem isOptimalCoupling_def (a : ι → ℝ) (b : κ → ℝ) (C P : Matrix ι κ ℝ) :
    IsOptimalCoupling a b C P =
      (P ∈ couplingRegion a b ∧ ∀ Q ∈ couplingRegion a b, otObjective C P ≤ otObjective C Q) := rfl
@[simp, grind =] theorem isOptimalCoupling_iff {a : ι → ℝ} {b : κ → ℝ} {C P : Matrix ι κ ℝ} :
    IsOptimalCoupling a b C P ↔
      P ∈ couplingRegion a b ∧ ∀ Q ∈ couplingRegion a b, otObjective C P ≤ otObjective C Q :=
  Iff.rfl
/-- An optimal coupling belongs to `couplingRegion a b`. -/
theorem IsOptimalCoupling.mem_couplingRegion {a : ι → ℝ} {b : κ → ℝ} {C P : Matrix ι κ ℝ}
    (hP : IsOptimalCoupling a b C P) : P ∈ couplingRegion a b := hP.1
/-- An optimal coupling achieves objective value at most that of any feasible coupling `Q`. -/
theorem IsOptimalCoupling.otObjective_le {a : ι → ℝ} {b : κ → ℝ} {C P Q : Matrix ι κ ℝ}
    (hP : IsOptimalCoupling a b C P) (hQ : Q ∈ couplingRegion a b) :
    otObjective C P ≤ otObjective C Q := hP.2 Q hQ

/-- Attainment of an optimal Kantorovich coupling whenever `couplingRegion a b` is nonempty. -/
theorem exists_isOptimalCoupling {a : ι → ℝ} {b : κ → ℝ} (C : Matrix ι κ ℝ)
    (hne : (couplingRegion a b).Nonempty) : ∃ P, IsOptimalCoupling a b C P := by
  obtain ⟨P, hP, hmin⟩ :=
    (isCompact_couplingRegion a b).exists_isMinOn hne (continuous_otObjective C).continuousOn
  exact ⟨P, hP, fun Q hQ ↦ hmin hQ⟩

/-- Any two optimal couplings for the same marginals and cost matrix have equal transport cost. -/
theorem otObjective_eq_of_isOptimalCoupling {a : ι → ℝ} {b : κ → ℝ} {C P Q : Matrix ι κ ℝ}
    (hP : IsOptimalCoupling a b C P) (hQ : IsOptimalCoupling a b C Q) :
    otObjective C P = otObjective C Q := le_antisymm (hP.2 Q hQ.1) (hQ.2 P hP.1)

/-- Optimal value `sInf (otObjective C '' couplingRegion a b)` of discrete optimal transport. -/
noncomputable def otOptimalCost (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) : ℝ :=
  sInf (otObjective C '' couplingRegion a b)
theorem otOptimalCost_def (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) :
    otOptimalCost a b C = sInf (otObjective C '' couplingRegion a b) := rfl
/-- `otOptimalCost a b C` equals `otObjective C P` at any optimal coupling `P`. -/
theorem otOptimalCost_eq_of_isOptimalCoupling {a : ι → ℝ} {b : κ → ℝ} {C P : Matrix ι κ ℝ}
    (hP : IsOptimalCoupling a b C P) : otOptimalCost a b C = otObjective C P := by
  rw [otOptimalCost_def]
  exact IsLeast.csInf_eq ⟨⟨P, hP.1, rfl⟩, by rintro _ ⟨Q, hQ, rfl⟩; exact hP.2 Q hQ⟩
/-- `otOptimalCost a b C` bounds below `otObjective C Q` for every feasible coupling `Q`. -/
theorem otOptimalCost_le_of_mem_couplingRegion {a : ι → ℝ} {b : κ → ℝ} {C Q : Matrix ι κ ℝ}
    (hQ : Q ∈ couplingRegion a b) : otOptimalCost a b C ≤ otObjective C Q := by
  obtain ⟨P, hP⟩ := exists_isOptimalCoupling C ⟨Q, hQ⟩
  rw [otOptimalCost_eq_of_isOptimalCoupling hP]; exact hP.2 Q hQ
/-- Nonnegativity of `otOptimalCost a b C` for nonnegative costs on a nonempty coupling region. -/
theorem otOptimalCost_nonneg {a : ι → ℝ} {b : κ → ℝ} {C : Matrix ι κ ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hne : (couplingRegion a b).Nonempty) : 0 ≤ otOptimalCost a b C := by
  obtain ⟨P, hP⟩ := exists_isOptimalCoupling C hne
  rw [otOptimalCost_eq_of_isOptimalCoupling hP]; exact otObjective_nonneg hC hP.1.1

/-- Discrete $q$-Wasserstein quantity `(otOptimalCost a b C) ^ (1 / q)` for cost `C`. -/
noncomputable def wassersteinDist (q : ℝ) (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) : ℝ :=
  (otOptimalCost a b C) ^ (1 / q)
theorem wassersteinDist_def (q : ℝ) (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) :
    wassersteinDist q a b C = (otOptimalCost a b C) ^ (1 / q) := rfl
/-- At any optimal coupling `P`, `wassersteinDist q a b C = (otObjective C P) ^ (1 / q)`. -/
theorem wassersteinDist_eq_of_isOptimalCoupling (q : ℝ) {a : ι → ℝ} {b : κ → ℝ}
    {C P : Matrix ι κ ℝ} (hP : IsOptimalCoupling a b C P) :
    wassersteinDist q a b C = (otObjective C P) ^ (1 / q) := by
  rw [wassersteinDist_def, otOptimalCost_eq_of_isOptimalCoupling hP]
/-- Nonnegativity of `wassersteinDist q a b C` for nonnegative costs on a nonempty region. -/
theorem wassersteinDist_nonneg (q : ℝ) {a : ι → ℝ} {b : κ → ℝ} {C : Matrix ι κ ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hne : (couplingRegion a b).Nonempty) :
    0 ≤ wassersteinDist q a b C :=
  Real.rpow_nonneg (otOptimalCost_nonneg hC hne) (1 / q)
/-- Raising `wassersteinDist q a b C` to `q ≠ 0` recovers `otOptimalCost a b C` when `C ≥ 0`. -/
theorem wassersteinDist_rpow_eq_otOptimalCost {q : ℝ} (hq : q ≠ 0) {a : ι → ℝ} {b : κ → ℝ}
    {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j) (hne : (couplingRegion a b).Nonempty) :
    (wassersteinDist q a b C) ^ q = otOptimalCost a b C := by
  rw [wassersteinDist_def, ← Real.rpow_mul (otOptimalCost_nonneg hC hne), one_div_mul_cancel hq,
    Real.rpow_one]

end OptimalTransport

/-! ### Kantorovich LP Kronecker constraint blocks, incidence matrix, and rank deficiency -/

section KantorovichLP

/-- Upper Kronecker block `e_κᵀ ⊗ I_ι` of the Kantorovich constraint matrix over `κ × ι`. -/
def otMatrixA1 (ι κ : Type*) [DecidableEq ι] : Matrix ι (κ × ι) ℝ :=
  ((Matrix.of fun (_ : Unit) (_ : κ) ↦ (1 : ℝ)) ⊗ₖ (1 : Matrix ι ι ℝ)).submatrix
    (Equiv.punitProd ι).symm id
theorem otMatrixA1_def (ι κ : Type*) [DecidableEq ι] :
    otMatrixA1 ι κ =
      ((Matrix.of fun (_ : Unit) (_ : κ) ↦ (1 : ℝ)) ⊗ₖ (1 : Matrix ι ι ℝ)).submatrix
        (Equiv.punitProd ι).symm id := rfl
@[simp, grind =] theorem otMatrixA1_apply {ι κ : Type*} [DecidableEq ι] (i : ι) (ji : κ × ι) :
    otMatrixA1 ι κ i ji = if i = ji.2 then 1 else 0 := by
  simp [otMatrixA1_def, Equiv.punitProd, Matrix.one_apply]

/-- Lower Kronecker block `I_κ ⊗ e_ιᵀ` of the Kantorovich constraint matrix over `κ × ι`. -/
def otMatrixA2 (ι κ : Type*) [DecidableEq κ] : Matrix κ (κ × ι) ℝ :=
  ((1 : Matrix κ κ ℝ) ⊗ₖ (Matrix.of fun (_ : Unit) (_ : ι) ↦ (1 : ℝ))).submatrix
    (Equiv.prodPUnit κ).symm id
theorem otMatrixA2_def (ι κ : Type*) [DecidableEq κ] :
    otMatrixA2 ι κ =
      ((1 : Matrix κ κ ℝ) ⊗ₖ (Matrix.of fun (_ : Unit) (_ : ι) ↦ (1 : ℝ))).submatrix
        (Equiv.prodPUnit κ).symm id := rfl
@[simp, grind =] theorem otMatrixA2_apply {ι κ : Type*} [DecidableEq κ] (j : κ) (ji : κ × ι) :
    otMatrixA2 ι κ j ji = if j = ji.1 then 1 else 0 := by
  simp [otMatrixA2_def, Equiv.prodPUnit, Matrix.one_apply]

/-- Full Kantorovich LP constraint matrix stacking `otMatrixA1 ι κ` above `otMatrixA2 ι κ`. -/
def otConstraintMatrix (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] :
    Matrix (ι ⊕ κ) (κ × ι) ℝ :=
  Matrix.of (Sum.elim (otMatrixA1 ι κ) (otMatrixA2 ι κ))
theorem otConstraintMatrix_def (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] :
    otConstraintMatrix ι κ = Matrix.of (Sum.elim (otMatrixA1 ι κ) (otMatrixA2 ι κ)) := rfl
@[simp, grind =] theorem otConstraintMatrix_inl {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (i : ι) (ji : κ × ι) :
    otConstraintMatrix ι κ (Sum.inl i) ji = if i = ji.2 then 1 else 0 := otMatrixA1_apply i ji
@[simp, grind =] theorem otConstraintMatrix_inr {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (j : κ) (ji : κ × ι) :
    otConstraintMatrix ι κ (Sum.inr j) ji = if j = ji.1 then 1 else 0 := otMatrixA2_apply j ji

/-- Bipartite minimum-cost flow incidence matrix stacking `otMatrixA2 ι κ` above `-otMatrixA1`. -/
def otIncidenceMatrix (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] :
    Matrix (κ ⊕ ι) (κ × ι) ℝ :=
  Matrix.of (Sum.elim (otMatrixA2 ι κ) (-otMatrixA1 ι κ))
theorem otIncidenceMatrix_def (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] :
    otIncidenceMatrix ι κ = Matrix.of (Sum.elim (otMatrixA2 ι κ) (-otMatrixA1 ι κ)) := rfl
@[simp, grind =] theorem otIncidenceMatrix_inl {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (j : κ) (ji : κ × ι) :
    otIncidenceMatrix ι κ (Sum.inl j) ji = if j = ji.1 then 1 else 0 := otMatrixA2_apply j ji
@[simp, grind =] theorem otIncidenceMatrix_inr {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (i : ι) (ji : κ × ι) :
    otIncidenceMatrix ι κ (Sum.inr i) ji = if i = ji.2 then -1 else 0 := by
  change -(otMatrixA1 ι κ i ji) = if i = ji.2 then -1 else 0
  rw [otMatrixA1_apply]; split_ifs <;> norm_num

/-- Stacked right-hand side vector `Sum.elim a b` of source and target marginals. -/
def otRhsVec {ι κ : Type*} (a : ι → ℝ) (b : κ → ℝ) : ι ⊕ κ → ℝ := Sum.elim a b
theorem otRhsVec_def {ι κ : Type*} (a : ι → ℝ) (b : κ → ℝ) : otRhsVec a b = Sum.elim a b := rfl
@[simp, grind =] theorem otRhsVec_inl {ι κ : Type*} (a : ι → ℝ) (b : κ → ℝ) (i : ι) :
    otRhsVec a b (Sum.inl i) = a i := rfl
@[simp, grind =] theorem otRhsVec_inr {ι κ : Type*} (a : ι → ℝ) (b : κ → ℝ) (j : κ) :
    otRhsVec a b (Sum.inr j) = b j := rfl

/-- Matrix-free action of `otMatrixA1 ι κ` on `X.vec`: computes the row sums `X *ᵥ onesVec κ`. -/
theorem otMatrixA1_mulVec_vec {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (X : Matrix ι κ ℝ) : otMatrixA1 ι κ *ᵥ X.vec = X *ᵥ onesVec κ := by
  ext i; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mulVec_onesVec]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.vec]

/-- Matrix-free action of `otMatrixA2 ι κ` on `X.vec`: computes column sums `Xᵀ *ᵥ onesVec ι`. -/
theorem otMatrixA2_mulVec_vec {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) : otMatrixA2 ι κ *ᵥ X.vec = Xᵀ *ᵥ onesVec ι := by
  ext j; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, transpose_mulVec_onesVec]
  simp [Matrix.vec]

/-- Matrix-free action of `(otMatrixA1 ι κ)ᵀ` on `u`: broadcasts `u` across columns. -/
theorem transpose_otMatrixA1_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) :
    (otMatrixA1 ι κ)ᵀ *ᵥ u = (Matrix.of fun i (_ : κ) ↦ u i).vec := by
  ext ⟨j, i⟩; simp [Matrix.mulVec, dotProduct]

/-- Matrix-free action of `(otMatrixA2 ι κ)ᵀ` on `w`: broadcasts `w` across rows. -/
theorem transpose_otMatrixA2_mulVec {ι κ : Type*} [Fintype κ] [DecidableEq κ] (w : κ → ℝ) :
    (otMatrixA2 ι κ)ᵀ *ᵥ w = (Matrix.of fun (_ : ι) j ↦ w j).vec := by
  ext ⟨j, i⟩; simp [Matrix.mulVec, dotProduct]

/-- Matrix-free action of `otConstraintMatrix ι κ` on `X.vec`. -/
theorem otConstraintMatrix_mulVec_vec {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (X : Matrix ι κ ℝ) :
    otConstraintMatrix ι κ *ᵥ X.vec = Sum.elim (X *ᵥ onesVec κ) (Xᵀ *ᵥ onesVec ι) := by
  ext (i | j)
  · simpa only [Matrix.mulVec, dotProduct, otConstraintMatrix_inl, otMatrixA1_apply, Sum.elim_inl]
      using congrFun (otMatrixA1_mulVec_vec X) i
  · simpa only [Matrix.mulVec, dotProduct, otConstraintMatrix_inr, otMatrixA2_apply, Sum.elim_inr]
      using congrFun (otMatrixA2_mulVec_vec X) j

/-- Matrix-free action of `otIncidenceMatrix ι κ` on `X.vec`. -/
theorem otIncidenceMatrix_mulVec_vec {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (X : Matrix ι κ ℝ) :
    otIncidenceMatrix ι κ *ᵥ X.vec = Sum.elim (Xᵀ *ᵥ onesVec ι) (-(X *ᵥ onesVec κ)) := by
  ext (j | i)
  · simpa only [Matrix.mulVec, dotProduct, otIncidenceMatrix_inl, otMatrixA2_apply, Sum.elim_inl]
      using congrFun (otMatrixA2_mulVec_vec X) j
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Sum.elim_inr, Pi.neg_apply,
      mulVec_onesVec, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.vec]

/-- Coordinatewise action of `(otConstraintMatrix ι κ)ᵀ` on a dual vector `y : ι ⊕ κ → ℝ`. -/
theorem transpose_otConstraintMatrix_mulVec_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (y : ι ⊕ κ → ℝ) (ji : κ × ι) :
    ((otConstraintMatrix ι κ)ᵀ *ᵥ y) ji = y (Sum.inl ji.2) + y (Sum.inr ji.1) := by
  rcases ji with ⟨j, i⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; simp

/-- Bipartite flow-conservation equations `otIncidenceMatrix ι κ *ᵥ P.vec = Sum.elim b (-a)` are
equivalent to `otConstraintMatrix ι κ *ᵥ P.vec = otRhsVec a b`. -/
theorem otIncidenceMatrix_mulVec_vec_eq_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (P : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    otIncidenceMatrix ι κ *ᵥ P.vec = Sum.elim b (-a) ↔
      otConstraintMatrix ι κ *ᵥ P.vec = otRhsVec a b := by
  rw [otIncidenceMatrix_mulVec_vec, otConstraintMatrix_mulVec_vec, otRhsVec_def]
  simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_inj]
  exact and_comm

/-- Exact equivalence between `P ∈ couplingRegion a b` and standard-form LP primal feasibility. -/
theorem mem_couplingRegion_iff_isPrimalFeasible {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ} :
    P ∈ couplingRegion a b ↔
      LinearProgramming.IsPrimalFeasible (otConstraintMatrix ι κ) (otRhsVec a b) P.vec := by
  rw [mem_couplingRegion_iff, LinearProgramming.isPrimalFeasible_iff,
    otConstraintMatrix_mulVec_vec, otRhsVec_def]
  have hnonneg : (∀ i j, 0 ≤ P i j) ↔ ∀ ji : κ × ι, 0 ≤ P.vec ji := by
    rw [Prod.forall]; exact ⟨fun h j i ↦ h i j, fun h i j ↦ h j i⟩
  have heq : (P *ᵥ onesVec κ = a ∧ Pᵀ *ᵥ onesVec ι = b) ↔
      Sum.elim (P *ᵥ onesVec κ) (Pᵀ *ᵥ onesVec ι) = Sum.elim a b := by
    simp [funext_iff, Sum.forall]
  rw [hnonneg, heq, and_comm]

/-- Equivalence between `IsOptimalCoupling a b C P` and `LinearProgramming.IsPrimalOptimal`. -/
theorem isOptimalCoupling_iff_isPrimalOptimal {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {a : ι → ℝ} {b : κ → ℝ} {C P : Matrix ι κ ℝ} :
    IsOptimalCoupling a b C P ↔
      LinearProgramming.IsPrimalOptimal (otConstraintMatrix ι κ) (otRhsVec a b) C.vec P.vec := by
  rw [isOptimalCoupling_iff, LinearProgramming.isPrimalOptimal_iff,
    mem_couplingRegion_iff_isPrimalFeasible]
  refine and_congr_right' ⟨fun h x' hx' ↦ ?_, fun h Q hQ ↦ ?_⟩
  · let Q : Matrix ι κ ℝ := Matrix.of fun i j ↦ x' (j, i)
    have hQvec : Q.vec = x' := rfl
    rw [← hQvec] at hx' ⊢
    rw [← otObjective_eq_vec_dotProduct, ← otObjective_eq_vec_dotProduct]
    exact h Q (mem_couplingRegion_iff_isPrimalFeasible.mpr hx')
  · rw [otObjective_eq_vec_dotProduct, otObjective_eq_vec_dotProduct]
    exact h Q.vec (mem_couplingRegion_iff_isPrimalFeasible.mp hQ)

/-- Characterization of LP dual feasibility `y (Sum.inl i) + y (Sum.inr j) ≤ C i j` for `A`. -/
theorem isDualFeasible_otConstraintMatrix_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {C : Matrix ι κ ℝ} {y : ι ⊕ κ → ℝ} :
    LinearProgramming.IsDualFeasible (otConstraintMatrix ι κ) C.vec y ↔
      ∀ (i : ι) (j : κ), y (Sum.inl i) + y (Sum.inr j) ≤ C i j := by
  rw [LinearProgramming.isDualFeasible_iff, Prod.forall]
  exact ⟨fun h i j ↦ by simpa [transpose_otConstraintMatrix_mulVec_apply] using h j i,
    fun h j i ↦ by simpa [transpose_otConstraintMatrix_mulVec_apply] using h i j⟩

/-- Kernel characterization `(otConstraintMatrix ι κ)ᵀ *ᵥ y = 0` via pairwise sums vanishing. -/
theorem transpose_otConstraintMatrix_mulVec_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {y : ι ⊕ κ → ℝ} :
    (otConstraintMatrix ι κ)ᵀ *ᵥ y = 0 ↔
      ∀ (i : ι) (j : κ), y (Sum.inl i) + y (Sum.inr j) = 0 := by
  rw [funext_iff, Prod.forall]
  exact ⟨fun h i j ↦ by simpa [transpose_otConstraintMatrix_mulVec_apply] using h j i,
    fun h j i ↦ by simpa [transpose_otConstraintMatrix_mulVec_apply] using h i j⟩

/-- On nonempty finite sets, `ker (otConstraintMatrix ι κ)ᵀ` is spanned by `[onesVec; -onesVec]`. -/
theorem ker_transpose_otConstraintMatrix_mulVecLin {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] :
    LinearMap.ker (otConstraintMatrix ι κ)ᵀ.mulVecLin =
      Submodule.span ℝ {Sum.elim (onesVec ι) (-onesVec κ)} := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨j₀⟩ := ‹Nonempty κ›
  ext y
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, transpose_otConstraintMatrix_mulVec_eq_zero_iff,
    Submodule.mem_span_singleton]
  refine ⟨fun hy ↦ ⟨-y (Sum.inr j₀), ?_⟩, ?_⟩
  · ext (i | j)
    · simp only [Pi.smul_apply, Sum.elim_inl, onesVec_apply, smul_eq_mul, mul_one]
      linarith [hy i j₀]
    · simp only [Pi.smul_apply, Sum.elim_inr, Pi.neg_apply, onesVec_apply, smul_eq_mul]
      linarith [hy i₀ j₀, hy i₀ j]
  · rintro ⟨c, rfl⟩ i j; simp

/-- The nullity of `(otConstraintMatrix ι κ)ᵀ` equals `1` whenever `ι` and `κ` are nonempty. -/
theorem finrank_ker_transpose_otConstraintMatrix_mulVecLin {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] :
    Module.finrank ℝ (LinearMap.ker (otConstraintMatrix ι κ)ᵀ.mulVecLin) = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [ker_transpose_otConstraintMatrix_mulVecLin]
  refine finrank_span_singleton fun h ↦ ?_
  have h1 : (Sum.elim (onesVec ι) (-onesVec κ)) (Sum.inl i₀) = 0 := congrFun h (Sum.inl i₀)
  norm_num at h1

/-- Rank deficiency by one of `otConstraintMatrix ι κ` in additive form. -/
theorem rank_otConstraintMatrix_add_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] :
    (otConstraintMatrix ι κ).rank + 1 = Fintype.card ι + Fintype.card κ := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (otConstraintMatrix ι κ)ᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
    finrank_ker_transpose_otConstraintMatrix_mulVecLin] at hrn
  have hrank : Module.finrank ℝ (LinearMap.range (otConstraintMatrix ι κ)ᵀ.mulVecLin) =
      (otConstraintMatrix ι κ).rank := Matrix.rank_transpose (otConstraintMatrix ι κ)
  rwa [hrank] at hrn

/-- Exact rank formula `(otConstraintMatrix ι κ).rank = Fintype.card ι + Fintype.card κ - 1`. -/
theorem rank_otConstraintMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] :
    (otConstraintMatrix ι κ).rank = Fintype.card ι + Fintype.card κ - 1 := by
  have h := rank_otConstraintMatrix_add_one (ι := ι) (κ := κ); omega

end KantorovichLP

/-! ### Pixel grid distances, problem dimensions, and relative Wasserstein error -/

section GridAndError

/-- Two-dimensional $\ell_1$ pixel cost matrix
`|(pos i).1 - (pos j).1| + |(pos i).2 - (pos j).2|`. -/
def gridCostL1 {idx : Type*} (pos : idx → ℝ × ℝ) : Matrix idx idx ℝ :=
  Matrix.of fun i j ↦ |(pos i).1 - (pos j).1| + |(pos i).2 - (pos j).2|
theorem gridCostL1_def {idx : Type*} (pos : idx → ℝ × ℝ) :
    gridCostL1 pos =
      Matrix.of fun i j ↦ |(pos i).1 - (pos j).1| + |(pos i).2 - (pos j).2| := rfl
@[simp, grind =] theorem gridCostL1_apply {idx : Type*} (pos : idx → ℝ × ℝ) (i j : idx) :
    gridCostL1 pos i j = |(pos i).1 - (pos j).1| + |(pos i).2 - (pos j).2| := rfl

/-- Two-dimensional Euclidean ($\ell_2$) pixel cost matrix. -/
noncomputable def gridCostL2 {idx : Type*} (pos : idx → ℝ × ℝ) : Matrix idx idx ℝ :=
  Matrix.of fun i j ↦ Real.sqrt (((pos i).1 - (pos j).1) ^ 2 + ((pos i).2 - (pos j).2) ^ 2)
theorem gridCostL2_def {idx : Type*} (pos : idx → ℝ × ℝ) :
    gridCostL2 pos = Matrix.of fun i j ↦
      Real.sqrt (((pos i).1 - (pos j).1) ^ 2 + ((pos i).2 - (pos j).2) ^ 2) := rfl
@[simp, grind =] theorem gridCostL2_apply {idx : Type*} (pos : idx → ℝ × ℝ) (i j : idx) :
    gridCostL2 pos i j =
      Real.sqrt (((pos i).1 - (pos j).1) ^ 2 + ((pos i).2 - (pos j).2) ^ 2) := rfl

/-- Two-dimensional Chebyshev ($\ell_\infty$) pixel cost matrix. -/
def gridCostLInf {idx : Type*} (pos : idx → ℝ × ℝ) : Matrix idx idx ℝ :=
  Matrix.of fun i j ↦ max |(pos i).1 - (pos j).1| |(pos i).2 - (pos j).2|
theorem gridCostLInf_def {idx : Type*} (pos : idx → ℝ × ℝ) :
    gridCostLInf pos =
      Matrix.of fun i j ↦ max |(pos i).1 - (pos j).1| |(pos i).2 - (pos j).2| := rfl
@[simp, grind =] theorem gridCostLInf_apply {idx : Type*} (pos : idx → ℝ × ℝ) (i j : idx) :
    gridCostLInf pos i j = max |(pos i).1 - (pos j).1| |(pos i).2 - (pos j).2| := rfl

/-- Entrywise nonnegativity of `gridCostL1`. -/
theorem gridCostL1_nonneg {idx : Type*} (pos : idx → ℝ × ℝ) (i j : idx) :
    0 ≤ gridCostL1 pos i j := add_nonneg (abs_nonneg _) (abs_nonneg _)
/-- Entrywise nonnegativity of `gridCostL2`. -/
theorem gridCostL2_nonneg {idx : Type*} (pos : idx → ℝ × ℝ) (i j : idx) :
    0 ≤ gridCostL2 pos i j := Real.sqrt_nonneg _
/-- Entrywise nonnegativity of `gridCostLInf`. -/
theorem gridCostLInf_nonneg {idx : Type*} (pos : idx → ℝ × ℝ) (i j : idx) :
    0 ≤ gridCostLInf pos i j := le_max_of_le_left (abs_nonneg _)

/-- Diagonal entries of `gridCostL1` vanish. -/
theorem gridCostL1_self {idx : Type*} (pos : idx → ℝ × ℝ) (i : idx) :
    gridCostL1 pos i i = 0 := by simp
/-- Diagonal entries of `gridCostL2` vanish. -/
theorem gridCostL2_self {idx : Type*} (pos : idx → ℝ × ℝ) (i : idx) :
    gridCostL2 pos i i = 0 := by simp
/-- Diagonal entries of `gridCostLInf` vanish. -/
theorem gridCostLInf_self {idx : Type*} (pos : idx → ℝ × ℝ) (i : idx) :
    gridCostLInf pos i i = 0 := by simp

/-- Symmetry of `gridCostL1`. -/
theorem gridCostL1_symm {idx : Type*} (pos : idx → ℝ × ℝ) (i j : idx) :
    gridCostL1 pos i j = gridCostL1 pos j i := by simp only [gridCostL1_apply, abs_sub_comm]
/-- Symmetry of `gridCostL2`. -/
theorem gridCostL2_symm {idx : Type*} (pos : idx → ℝ × ℝ) (i j : idx) :
    gridCostL2 pos i j = gridCostL2 pos j i := by simp only [gridCostL2_apply]; congr 1; ring
/-- Symmetry of `gridCostLInf`. -/
theorem gridCostLInf_symm {idx : Type*} (pos : idx → ℝ × ℝ) (i j : idx) :
    gridCostLInf pos i j = gridCostLInf pos j i := by simp only [gridCostLInf_apply, abs_sub_comm]

/-- Two-dimensional square pixel index grid `Fin res × Fin res` of side resolution `res`. -/
abbrev PixelGrid (res : ℕ) : Type := Fin res × Fin res

/-- Standard two-dimensional integer pixel coordinates `(r, c) ↦ ((r : ℝ), (c : ℝ))`. -/
def pixelCoords (k : ℕ) (p : PixelGrid k) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))
theorem pixelCoords_def (k : ℕ) (p : PixelGrid k) : pixelCoords k p = ((p.1 : ℝ), (p.2 : ℝ)) := rfl
@[simp, grind =] theorem pixelCoords_fst (k : ℕ) (p : PixelGrid k) :
    (pixelCoords k p).1 = (p.1 : ℝ) := rfl
@[simp, grind =] theorem pixelCoords_snd (k : ℕ) (p : PixelGrid k) :
    (pixelCoords k p).2 = (p.2 : ℝ) := rfl

private lemma abs_sub_fin_le_cast {k : ℕ} (x y : Fin k) : |(x : ℝ) - (y : ℝ)| ≤ (k : ℝ) := by
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x.val
  have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y.val
  have hxk : (x : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr x.isLt.le
  have hyk : (y : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr y.isLt.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Linear diameter bound `gridCostL1 (pixelCoords k) p q ≤ 2 * k` on a `k × k` pixel grid. -/
theorem gridCostL1_pixelCoords_le {k : ℕ} (p q : PixelGrid k) :
    gridCostL1 (pixelCoords k) p q ≤ 2 * (k : ℝ) := by
  simp only [gridCostL1_apply, pixelCoords_fst, pixelCoords_snd]
  linarith [abs_sub_fin_le_cast p.1 q.1, abs_sub_fin_le_cast p.2 q.2]

/-- Linear diameter bound `gridCostL2 (pixelCoords k) p q ≤ √2 * k` on a `k × k` pixel grid. -/
theorem gridCostL2_pixelCoords_le {k : ℕ} (p q : PixelGrid k) :
    gridCostL2 (pixelCoords k) p q ≤ Real.sqrt 2 * (k : ℝ) := by
  simp only [gridCostL2_apply, pixelCoords_fst, pixelCoords_snd]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg 2) (Nat.cast_nonneg k), ?_⟩
  have h1 : ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg ((p.1 : ℝ) - (q.1 : ℝ)),
      abs_sub_fin_le_cast p.1 q.1]) (abs_sub_fin_le_cast p.1 q.1)
  have h2 : ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg ((p.2 : ℝ) - (q.2 : ℝ)),
      abs_sub_fin_le_cast p.2 q.2]) (abs_sub_fin_le_cast p.2 q.2)
  have hsq : (Real.sqrt 2 * (k : ℝ)) ^ 2 = 2 * (k : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith

/-- Linear diameter bound `gridCostLInf (pixelCoords k) p q ≤ k` on a `k × k` pixel grid. -/
theorem gridCostLInf_pixelCoords_le {k : ℕ} (p q : PixelGrid k) :
    gridCostLInf (pixelCoords k) p q ≤ (k : ℝ) := by
  simp only [gridCostLInf_apply, pixelCoords_fst, pixelCoords_snd]
  exact max_le (abs_sub_fin_le_cast p.1 q.1) (abs_sub_fin_le_cast p.2 q.2)

/-- Number of pixels `res ^ 2` in a `res × res` image grid `PixelGrid res`. -/
theorem card_pixelGrid (res : ℕ) : Fintype.card (PixelGrid res) = res ^ 2 := by simp [PixelGrid, sq]
/-- Number of Kantorovich LP equality constraints `2 * res ^ 2` between two `res × res` images. -/
theorem card_pixelGrid_constraints (res : ℕ) :
    Fintype.card (PixelGrid res ⊕ PixelGrid res) = 2 * res ^ 2 := by
  rw [Fintype.card_sum, card_pixelGrid, two_mul]
/-- Number of Kantorovich LP primal variables `res ^ 4` between two `res × res` images. -/
theorem card_pixelGrid_vars (res : ℕ) :
    Fintype.card (PixelGrid res × PixelGrid res) = res ^ 4 := by
  rw [Fintype.card_prod, card_pixelGrid]; ring
/-- Rank `2 * res ^ 2 - 1` of the Kantorovich constraint matrix on nonempty `PixelGrid res`. -/
theorem rank_otConstraintMatrix_pixelGrid {res : ℕ} (hres : 0 < res) :
    (otConstraintMatrix (PixelGrid res) (PixelGrid res)).rank = 2 * res ^ 2 - 1 := by
  have : Nonempty (Fin res) := ⟨⟨0, hres⟩⟩
  rw [rank_otConstraintMatrix, card_pixelGrid, two_mul]

/-- Relative Wasserstein error `|(wIPM - wRef) / wRef|` comparing `wIPM` against `wRef`. -/
noncomputable def relWassersteinError (wIPM wRef : ℝ) : ℝ := |(wIPM - wRef) / wRef|
theorem relWassersteinError_def (wIPM wRef : ℝ) :
    relWassersteinError wIPM wRef = |(wIPM - wRef) / wRef| := rfl
/-- Nonnegativity of `relWassersteinError`. -/
theorem relWassersteinError_nonneg (wIPM wRef : ℝ) : 0 ≤ relWassersteinError wIPM wRef :=
  abs_nonneg _
@[simp] theorem relWassersteinError_self (wRef : ℝ) : relWassersteinError wRef wRef = 0 := by
  simp [relWassersteinError_def]

/-- For `wRef ≠ 0`, `relWassersteinError wIPM wRef = 0` holds if and only if `wIPM = wRef`. -/
theorem relWassersteinError_eq_zero_iff {wIPM wRef : ℝ} (hw : wRef ≠ 0) :
    relWassersteinError wIPM wRef = 0 ↔ wIPM = wRef := by
  rw [relWassersteinError_def, abs_eq_zero, div_eq_zero_iff, sub_eq_zero]; exact or_iff_left hw
/-- Error identity `|wIPM - wRef| = relWassersteinError wIPM wRef * |wRef|` for `wRef ≠ 0`. -/
theorem abs_sub_eq_relWassersteinError_mul {wIPM wRef : ℝ} (hw : wRef ≠ 0) :
    |wIPM - wRef| = relWassersteinError wIPM wRef * |wRef| := by
  rw [relWassersteinError_def, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr hw)]
/-- Bounding `relWassersteinError wIPM wRef ≤ tol` for `wRef ≠ 0` bounds `|wIPM - wRef|`. -/
theorem abs_sub_le_of_relWassersteinError_le {wIPM wRef tol : ℝ} (hw : wRef ≠ 0)
    (h : relWassersteinError wIPM wRef ≤ tol) :
    |wIPM - wRef| ≤ tol * |wRef| := by
  rw [abs_sub_eq_relWassersteinError_mul hw]; exact mul_le_mul_of_nonneg_right h (abs_nonneg wRef)

end GridAndError

/-! ### Non-vacuity witness on a two-source, two-sink optimal transport problem -/

section Witness

/-- Concrete non-vacuity check on `Fin 2` with non-uniform marginals `![1, 2]` and `![2, 1]` and
one-dimensional $\ell_1$ grid cost `C = gridCostL1 (fun i : Fin 2 ↦ ((i : ℝ), 0))`: the sparse
vertex coupling `!![1, 0; 1, 1]` is both `IsOptimalCoupling` and `LinearProgramming.IsPrimalOptimal`
with optimal cost `1`, and `(otConstraintMatrix (Fin 2) (Fin 2)).rank = 3`. -/
theorem exists_optimal_coupling_and_rank_fin_two :
    let a : Fin 2 → ℝ := ![1, 2]
    let b : Fin 2 → ℝ := ![2, 1]
    let C : Matrix (Fin 2) (Fin 2) ℝ := gridCostL1 (fun i : Fin 2 ↦ ((i : ℝ), 0))
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
    IsOptimalCoupling a b C P ∧
      LinearProgramming.IsPrimalOptimal (otConstraintMatrix (Fin 2) (Fin 2))
        (otRhsVec a b) C.vec P.vec ∧
      otOptimalCost a b C = 1 ∧
      (otConstraintMatrix (Fin 2) (Fin 2)).rank = 3 := by
  intro a b C P
  have hP_mem : P ∈ couplingRegion a b := by
    rw [mem_couplingRegion_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [P]
    · fin_cases i <;> norm_num [Fin.sum_univ_two, P, a]
    · fin_cases j <;> norm_num [Fin.sum_univ_two, P, b]
  have hP_cost : otObjective C P = 1 := by
    norm_num [otObjective_def, Fin.sum_univ_two, C, P, gridCostL1_apply]
  have hP_opt : IsOptimalCoupling a b C P := by
    refine ⟨hP_mem, fun Q hQ ↦ ?_⟩
    rw [hP_cost]
    have hrow0 : Q 0 0 + Q 0 1 = 1 := by
      simpa [Fin.sum_univ_two, a] using row_sum_of_mem_couplingRegion hQ 0
    have hcol0 : Q 0 0 + Q 1 0 = 2 := by
      simpa [Fin.sum_univ_two, b] using col_sum_of_mem_couplingRegion hQ 0
    have hnn01 : 0 ≤ Q 0 1 := hQ.1 0 1
    have hQ_cost : otObjective C Q = Q 0 1 + Q 1 0 := by
      simp [otObjective_def, Fin.sum_univ_two, C, gridCostL1_apply]
    linarith
  refine ⟨hP_opt, isOptimalCoupling_iff_isPrimalOptimal.mp hP_opt, ?_, ?_⟩
  · rw [otOptimalCost_eq_of_isOptimalCoupling hP_opt, hP_cost]
  · rw [rank_otConstraintMatrix]; norm_num

end Witness

end Papers.arxiv_2206_11009
