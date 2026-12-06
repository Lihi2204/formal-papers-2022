module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jannatul Ferdous Ema, Jing-Mei
   Qiu, "A Local Macroscopic Conservative (LoMaC) low rank tensor method with the discontinuous
   Galerkin method for the Vlasov dynamics", arXiv:2210.07208 (v1),
   https://arxiv.org/abs/2210.07208v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.BrokenPolynomials
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.NodalAdvection
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nodal Discontinuous Galerkin Discretization on Cartesian 1D1V Meshes

Formalization of Section 3.1 of Guo, Ema, and Qiu (`arXiv:2210.07208v1`): symmetric
Gauss-Legendre rule on `[-1/2, 1/2]`, Cartesian 1D/1D1V meshes, piecewise `Q^k` nodal Lagrange
spaces, weak-to-nodal DG equivalence, 1D upwind DG operators with constant annihilation and
SBP/periodic conservation, and a counterexample for the upwind sign in Section 3.1.
-/

public section
open scoped Polynomial
namespace Papers.arxiv_2210_07208
open Polynomial (C X eval derivative natDegree eval_mul eval_add eval_sub eval_C eval_X eval_comp
  eval_one eval_zero natDegree_mul_le natDegree_add_le natDegree_sub_le natDegree_C_mul_le
  natDegree_mul_C_le natDegree_comp_le natDegree_derivative_le natDegree_X_le natDegree_C)
open Quadrature (gaussLegendreUnitNodes gaussLegendreUnitRule
  isExactOfDegree_gaussLegendreUnitRule isPositive_gaussLegendreUnitRule
  strictMono_gaussLegendreUnitNodes injective_gaussLegendreUnitNodes
  gaussLegendreUnitNodes_mem_Ioo shiftedLegendreReal eq_gaussLegendreUnitNodes_of_strictMono_roots
  factorial_mul_shiftedLegendreReal_eq eval_shiftedLegendreReal_gaussLegendreUnitNodes UnitRule
  eq_interpolatoryUnitRule_of_isExactOfDegree)

section RefGL
variable (k : ℕ) (ig : Fin (k + 1))
/-- `(k + 1)`-point Gauss-Legendre reference nodes and weights on `[-1/2, 1/2]`. -/
@[expose] noncomputable def refGLNodes : ℝ := gaussLegendreUnitNodes k ig - 1 / 2
theorem refGLNodes_def : refGLNodes k = fun ig ↦ gaussLegendreUnitNodes k ig - 1 / 2 := rfl
@[simp, grind =] theorem refGLNodes_apply :
    refGLNodes k ig = gaussLegendreUnitNodes k ig - 1 / 2 := rfl
/-- `(k + 1)`-point Gauss-Legendre reference weights on `[-1/2, 1/2]`. -/
@[expose] noncomputable def refGLWeights : ℝ := (gaussLegendreUnitRule k).weights ig
theorem refGLWeights_def : refGLWeights k = fun ig ↦ (gaussLegendreUnitRule k).weights ig := rfl
@[simp, grind =] theorem refGLWeights_apply :
    refGLWeights k ig = (gaussLegendreUnitRule k).weights ig := rfl
theorem strictMono_refGLNodes : StrictMono (refGLNodes k) := fun _ _ hij ↦
  sub_lt_sub_right (strictMono_gaussLegendreUnitNodes k hij) (1 / 2)
theorem injective_refGLNodes : Function.Injective (refGLNodes k) :=
  (strictMono_refGLNodes k).injective
theorem refGLNodes_mem_Ioo : refGLNodes k ig ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
  have h := gaussLegendreUnitNodes_mem_Ioo k ig
  rw [refGLNodes_apply]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
theorem refGLWeights_pos : 0 < refGLWeights k ig := isPositive_gaussLegendreUnitRule k ig
theorem sum_refGLWeights : ∑ ig : Fin (k + 1), refGLWeights k ig = 1 :=
  (isExactOfDegree_gaussLegendreUnitRule k).sum_weights
theorem exact_refGL {p : ℝ[X]} (hp : p.natDegree ≤ 2 * k + 1) :
    ∑ ig : Fin (k + 1), refGLWeights k ig * p.eval (refGLNodes k ig) =
      ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), p.eval ξ := by
  have h := (isExactOfDegree_gaussLegendreUnitRule k).evalInterval_poly (-1 / 2) 1 hp
  simp only [UnitRule.evalInterval_apply, Quadrature.gaussLegendreUnitRule_nodes, smul_eq_mul,
    one_mul, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
  exact (Finset.sum_congr rfl fun _ _ ↦ by
    rw [refGLWeights_apply, refGLNodes_apply, sub_eq_neg_add, neg_div]).trans h
private theorem iter_deriv_one_sub (m : ℕ) (q : ℝ[X]) :
    derivative^[m] (q.comp (1 - X)) = C ((-1 : ℝ) ^ m) * (derivative^[m] q).comp (1 - X) := by
  induction m with
  | zero => simp
  | succ m ih => simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul,
      Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub, pow_succ, map_mul, map_neg, map_one]; ring
private theorem eval_shiftedLegendre_one_sub (n : ℕ) (t : ℝ) :
    (shiftedLegendreReal n).eval (1 - t) = (-1 : ℝ) ^ n * (shiftedLegendreReal n).eval t := by
  let P0 : ℝ[X] := X ^ n * (1 - X) ^ n
  have hP : P0.comp (1 - X) = P0 := by
    simp only [P0, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.sub_comp, Polynomial.one_comp]; ring
  have hc := congrArg (eval t) (iter_deriv_one_sub n P0)
  rw [hP, ← factorial_mul_shiftedLegendreReal_eq n] at hc
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_one, eval_X] at hc
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (by
    linear_combination (-(n.factorial : ℝ) * (shiftedLegendreReal n).eval (1 - t)) *
      hsq - (-1 : ℝ) ^ n * hc)
theorem gaussLegendreUnitNodes_rev :
    gaussLegendreUnitNodes k ig.rev = 1 - gaussLegendreUnitNodes k ig := by
  have hAt := congrFun (eq_gaussLegendreUnitNodes_of_strictMono_roots (fun _ _ hij ↦
    sub_lt_sub_left (strictMono_gaussLegendreUnitNodes k (Fin.rev_lt_rev.mpr hij)) 1)
    fun j ↦ by rw [eval_shiftedLegendre_one_sub,
      eval_shiftedLegendreReal_gaussLegendreUnitNodes, mul_zero]) ig.rev
  rw [Fin.rev_rev] at hAt; exact hAt.symm
/-- Reflection symmetry of reference Gauss-Legendre nodes and weights. -/
theorem refGLNodes_rev : refGLNodes k ig.rev = -refGLNodes k ig := by
  rw [refGLNodes_apply, refGLNodes_apply, gaussLegendreUnitNodes_rev]; ring
theorem refGLWeights_rev : refGLWeights k ig.rev = refGLWeights k ig := by
  let Q : UnitRule (k + 1) := ⟨gaussLegendreUnitNodes k, fun j ↦ refGLWeights k j.rev⟩
  have hQ : Q.IsExactOfDegree k := fun p hp ↦ by
    have h1x : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have hq : (p.comp (1 - X)).natDegree ≤ 2 * k + 1 :=
      (natDegree_comp_le.trans (Nat.mul_le_mul_left _ h1x)).trans (by omega)
    have hsum : Q.eval (fun t ↦ p.eval t) = (gaussLegendreUnitRule k).eval
        fun t ↦ (p.comp (1 - X)).eval t := by
      simp only [Q, UnitRule.eval_apply, Quadrature.gaussLegendreUnitRule_nodes, smul_eq_mul,
        ← refGLWeights_apply]
      exact (Equiv.sum_comp Fin.revPerm _).symm.trans
        (Finset.sum_congr rfl fun j _ ↦ by simp [gaussLegendreUnitNodes_rev])
    rw [hsum, isExactOfDegree_gaussLegendreUnitRule k _ hq]
    simpa [eval_comp] using intervalIntegral.integral_comp_sub_left
      (fun t ↦ p.eval t) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simpa [Q] using congrFun (congrArg UnitRule.weights
    (eq_interpolatoryUnitRule_of_isExactOfDegree (injective_gaussLegendreUnitNodes k) hQ)) ig

/-- 1D nodal Lagrange basis polynomial `L_{ig}` on `refGLNodes k`. -/
@[expose] noncomputable def lagrange1D : ℝ[X] := Lagrange.basis Finset.univ (refGLNodes k) ig
theorem lagrange1D_def : lagrange1D k ig = Lagrange.basis Finset.univ (refGLNodes k) ig := rfl
@[grind =] theorem lagrange1D_eval_node (ig' : Fin (k + 1)) :
    (lagrange1D k ig).eval (refGLNodes k ig') = if ig = ig' then 1 else 0 := by
  rw [lagrange1D_def]; split_ifs with h
  · subst h; exact Lagrange.eval_basis_self (injective_refGLNodes k).injOn (Finset.mem_univ _)
  · exact Lagrange.eval_basis_of_ne h (Finset.mem_univ _)
theorem sum_lagrange1D_eval (ξ : ℝ) : ∑ ig : Fin (k + 1), (lagrange1D k ig).eval ξ = 1 := by
  simp_rw [lagrange1D_def]; rw [← Polynomial.eval_finsetSum,
    Lagrange.sum_basis (injective_refGLNodes k).injOn Finset.univ_nonempty, eval_one]
theorem natDegree_lagrange1D_le : (lagrange1D k ig).natDegree ≤ k := by
  have hd := Lagrange.natDegree_basis (injective_refGLNodes k).injOn (Finset.mem_univ ig)
  simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd
  exact lagrange1D_def k ig ▸ hd.le
theorem sum_lagrange1D_derivative_eval (ξ : ℝ) :
    ∑ ig : Fin (k + 1), (lagrange1D k ig).derivative.eval ξ = 0 := by
  simp_rw [lagrange1D_def]; rw [← Polynomial.eval_finsetSum, ← map_sum,
    Lagrange.sum_basis (injective_refGLNodes k).injOn Finset.univ_nonempty,
    Polynomial.derivative_one, eval_zero]
end RefGL
private theorem sum_mul_lagrange1D_basis {k : ℕ} (ig : Fin (k + 1)) (f : Fin (k + 1) → ℝ) :
    ∑ ig' : Fin (k + 1), f ig' * (lagrange1D k ig').eval (refGLNodes k ig) = f ig :=
  (Finset.sum_eq_single ig (fun _ _ hij ↦ by simp only [lagrange1D_eval_node, hij,
    ↓reduceIte, mul_zero]) fun h ↦ absurd (Finset.mem_univ ig) h).trans
    (by simp only [lagrange1D_eval_node, ↓reduceIte, mul_one])

/-- A 1D Cartesian partition of `[iface 0, iface (Fin.last numCells)]` into `numCells` cells. -/
structure GridPartition1D where
  /-- Number of cells in the 1D partition. -/
  numCells : ℕ
  /-- Positivity of cell count. -/
  numCells_pos : 0 < numCells
  /-- Strictly increasing cell interface coordinates `x_{i - 1/2}`. -/
  iface : Fin (numCells + 1) → ℝ
  /-- Strict monotonicity of the cell interfaces. -/
  iface_strictMono : StrictMono iface
/-- Any `GridPartition1D` has nonzero cell count. -/
instance instNeZeroNumCells (M : GridPartition1D) : NeZero M.numCells := ⟨M.numCells_pos.ne'⟩

namespace GridPartition1D
section Defs
variable (M : GridPartition1D) (k : ℕ) (i : Fin M.numCells) (ig : Fin (k + 1))
/-- Left interface coordinate `x_{i - 1/2}` of cell `i`. -/
@[expose] def cellLeft : ℝ := M.iface i.castSucc
theorem cellLeft_def : M.cellLeft = fun i ↦ M.iface i.castSucc := rfl
@[simp, grind =] theorem cellLeft_apply : M.cellLeft i = M.iface i.castSucc := rfl
/-- Right interface coordinate `x_{i + 1/2}` of cell `i`. -/
@[expose] def cellRight : ℝ := M.iface i.succ
theorem cellRight_def : M.cellRight = fun i ↦ M.iface i.succ := rfl
@[simp, grind =] theorem cellRight_apply : M.cellRight i = M.iface i.succ := rfl
/-- Width `h_{x, i} = x_{i + 1/2} - x_{i - 1/2}` of cell `i`. -/
@[expose] def cellWidth : ℝ := M.iface i.succ - M.iface i.castSucc
theorem cellWidth_def : M.cellWidth = fun i ↦ M.iface i.succ - M.iface i.castSucc := rfl
@[simp, grind =] theorem cellWidth_apply : M.cellWidth i = M.iface i.succ - M.iface i.castSucc :=
  rfl
/-- Center `x_i = (x_{i - 1/2} + x_{i + 1/2}) / 2` of cell `i`. -/
@[expose] noncomputable def cellCenter : ℝ := (M.iface i.castSucc + M.iface i.succ) / 2
theorem cellCenter_def : M.cellCenter = fun i ↦ (M.iface i.castSucc + M.iface i.succ) / 2 := rfl
@[simp, grind =] theorem cellCenter_apply :
    M.cellCenter i = (M.iface i.castSucc + M.iface i.succ) / 2 := rfl
/-- Affine reference coordinate `(x - x_i) / h_{x, i}` on cell `i`. -/
@[expose] noncomputable def refCoord (x : ℝ) : ℝ := (x - M.cellCenter i) / M.cellWidth i
theorem refCoord_def : M.refCoord i = fun x ↦ (x - M.cellCenter i) / M.cellWidth i := rfl
@[simp, grind =] theorem refCoord_apply (x : ℝ) :
    M.refCoord i x = (x - M.cellCenter i) / M.cellWidth i := rfl
/-- Physical Gauss-Legendre node `x_{i, ig}` on cell `i`. -/
@[expose] noncomputable def physNode : ℝ := M.cellCenter i + M.cellWidth i * refGLNodes k ig
theorem physNode_def :
    M.physNode k i = fun ig ↦ M.cellCenter i + M.cellWidth i * refGLNodes k ig := rfl
@[simp, grind =] theorem physNode_apply :
    M.physNode k i ig = M.cellCenter i + M.cellWidth i * refGLNodes k ig := rfl
/-- Physical Gauss-Legendre weight `h_{x, i} \omega_{ig}` on cell `i`. -/
@[expose] noncomputable def physWeight : ℝ := M.cellWidth i * refGLWeights k ig
theorem physWeight_def : M.physWeight k i = fun ig ↦ M.cellWidth i * refGLWeights k ig := rfl
@[simp, grind =] theorem physWeight_apply :
    M.physWeight k i ig = M.cellWidth i * refGLWeights k ig := rfl
theorem cellLeft_lt_cellRight : M.cellLeft i < M.cellRight i :=
  M.iface_strictMono Fin.castSucc_lt_succ
theorem cellWidth_pos : 0 < M.cellWidth i := sub_pos.mpr (M.cellLeft_lt_cellRight i)
theorem cellWidth_ne_zero : M.cellWidth i ≠ 0 := (M.cellWidth_pos i).ne'
theorem cellLeft_eq_cellCenter_sub : M.cellLeft i = M.cellCenter i - M.cellWidth i / 2 := by
  simp; ring
theorem cellRight_eq_cellCenter_add : M.cellRight i = M.cellCenter i + M.cellWidth i / 2 := by
  simp; ring
theorem refCoord_cellLeft : M.refCoord i (M.cellLeft i) = -1 / 2 := by
  have hw := M.cellWidth_ne_zero i; rw [refCoord_apply, M.cellLeft_eq_cellCenter_sub]
  field_simp [hw]; ring
theorem refCoord_cellRight : M.refCoord i (M.cellRight i) = 1 / 2 := by
  have hw := M.cellWidth_ne_zero i; rw [refCoord_apply, M.cellRight_eq_cellCenter_add]
  field_simp [hw]; ring
theorem refCoord_physNode : M.refCoord i (M.physNode k i ig) = refGLNodes k ig := by
  have hw := M.cellWidth_ne_zero i; rw [refCoord_apply, physNode_apply]; field_simp [hw]; ring
theorem physNode_mem_Ioo : M.physNode k i ig ∈ Set.Ioo (M.cellLeft i) (M.cellRight i) := by
  have h := refGLNodes_mem_Ioo k ig; have hw := M.cellWidth_pos i
  rw [physNode_apply, M.cellLeft_eq_cellCenter_sub, M.cellRight_eq_cellCenter_add]
  exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
theorem strictMono_physNode_cell : StrictMono (M.physNode k i) := fun _ _ hij ↦ by
  simp only [physNode_apply]
  linarith [mul_lt_mul_of_pos_left (strictMono_refGLNodes k hij) (M.cellWidth_pos i)]
theorem injective_physNode :
    Function.Injective (fun p : Fin M.numCells × Fin (k + 1) ↦ M.physNode k p.1 p.2) := by
  have hlt : ∀ {c1 c2} (g1 g2), c1 < c2 → M.physNode k c1 g1 < M.physNode k c2 g2 :=
    fun g1 g2 hi ↦ (M.physNode_mem_Ioo k _ g1).2.trans_le
      ((M.iface_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hi)).trans_lt
        (M.physNode_mem_Ioo k _ g2).1).le
  rintro ⟨c1, g1⟩ ⟨c2, g2⟩ hEq; rcases lt_trichotomy c1 c2 with hi | rfl | hi
  · exact absurd hEq (hlt g1 g2 hi).ne
  · exact Prod.ext rfl ((M.strictMono_physNode_cell k c1).injective hEq)
  · exact absurd hEq.symm (hlt g2 g1 hi).ne
theorem physWeight_pos : 0 < M.physWeight k i ig :=
  mul_pos (M.cellWidth_pos i) (refGLWeights_pos k ig)
theorem sum_physWeight_cell : ∑ ig : Fin (k + 1), M.physWeight k i ig = M.cellWidth i := by
  simp_rw [physWeight_apply, ← Finset.mul_sum, sum_refGLWeights, mul_one]
/-- Exact physical and reference quadrature on cell `i` for degree `≤ 2 * k + 1`. -/
theorem exact_quadrature_cell {p : ℝ[X]} (hp : p.natDegree ≤ 2 * k + 1) :
    ∑ ig : Fin (k + 1), M.physWeight k i ig * p.eval (M.physNode k i ig) =
      ∫ x in (M.cellLeft i)..(M.cellRight i), p.eval x := by
  have h := (isExactOfDegree_gaussLegendreUnitRule k).evalInterval_poly
    (M.cellLeft i) (M.cellWidth i) hp
  simp only [UnitRule.evalInterval_apply, Quadrature.gaussLegendreUnitRule_nodes,
    smul_eq_mul, Finset.mul_sum, show M.cellLeft i + M.cellWidth i = M.cellRight i by simp] at h
  exact (Finset.sum_congr rfl fun ig _ ↦ by
    rw [show M.cellLeft i + M.cellWidth i * gaussLegendreUnitNodes k ig = M.physNode k i ig by
      rw [M.cellLeft_eq_cellCenter_sub, physNode_apply, refGLNodes_apply]; ring,
      physWeight_apply, refGLWeights_apply]; ring).trans h
private theorem natDeg_aff_le (a b : ℝ) : (C a + C b * X).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (by
    simp only [natDegree_C, zero_le, max_eq_right]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le)
theorem exact_refCoord_cell {p : ℝ[X]} (hp : p.natDegree ≤ 2 * k + 1) :
    M.cellWidth i * ∑ ig : Fin (k + 1), refGLWeights k ig * p.eval (refGLNodes k ig) =
      ∫ x in (M.cellLeft i)..(M.cellRight i), p.eval (M.refCoord i x) := by
  let aff := C (-M.cellCenter i / M.cellWidth i) + C (M.cellWidth i)⁻¹ * X
  have hq : (p.comp aff).natDegree ≤ 2 * k + 1 :=
    (natDegree_comp_le.trans (Nat.mul_le_mul_left _ (natDeg_aff_le _ _))).trans
      (by simpa using hp)
  have hev : ∀ x, (p.comp aff).eval x = p.eval (M.refCoord i x) := fun x ↦ by
    simp only [aff, eval_comp, eval_add, eval_C, eval_mul, eval_X, M.refCoord_apply]
    exact congrArg p.eval (by ring)
  simp_rw [← hev]; rw [← M.exact_quadrature_cell k i hq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [hev, M.refCoord_physNode, M.physWeight_apply]; ring
end Defs

theorem isIntervalMesh_iface (M : GridPartition1D) :
    NumericalAnalysis.DiscontinuousGalerkin.IsIntervalMesh M.iface :=
  (NumericalAnalysis.DiscontinuousGalerkin.isIntervalMesh_iff M.iface).mpr M.iface_strictMono

theorem cellWidth_eq_meshStep (M : GridPartition1D) (i : Fin M.numCells) :
    M.cellWidth i = NumericalAnalysis.DiscontinuousGalerkin.meshStep M.iface i := by
  rfl

/-- Maximum mesh step `h_x = \max_i h_{x, i}` (`algorithm.tex:67`). -/
noncomputable def maxCellWidth (M : GridPartition1D) : ℝ :=
  Finset.univ.sup' ⟨⟨0, M.numCells_pos⟩, Finset.mem_univ _⟩ fun i ↦ M.cellWidth i

theorem cellWidth_le_maxCellWidth (M : GridPartition1D) (i : Fin M.numCells) :
    M.cellWidth i ≤ M.maxCellWidth :=
  Finset.le_sup' (fun j ↦ M.cellWidth j) (Finset.mem_univ i)

theorem maxCellWidth_pos (M : GridPartition1D) : 0 < M.maxCellWidth :=
  lt_of_lt_of_le (M.cellWidth_pos ⟨0, M.numCells_pos⟩)
    (M.cellWidth_le_maxCellWidth ⟨0, M.numCells_pos⟩)

theorem exists_cellWidth_eq_maxCellWidth (M : GridPartition1D) :
    ∃ i : Fin M.numCells, M.cellWidth i = M.maxCellWidth :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, M.numCells_pos⟩, Finset.mem_univ _⟩
    fun j ↦ M.cellWidth j
  ⟨i, hi.symm⟩
end GridPartition1D

/-- 1D1V tensor-product Cartesian phase-space mesh of polynomial degree `k`. -/
structure PhaseMesh1D1V (k : ℕ) where
  /-- Spatial partition along `x`. -/
  xMesh : GridPartition1D
  /-- Velocity partition along `v`. -/
  vMesh : GridPartition1D

section CellPoly
variable {k : ℕ} (PM : PhaseMesh1D1V k) (i : Fin PM.xMesh.numCells) (j : Fin PM.vMesh.numCells)
  (c : Fin (k + 1) → Fin (k + 1) → ℝ)
/-- `Q^k` nodal expansion on cell `(i, j)`. -/
@[expose] noncomputable def nodalCellPoly (x v : ℝ) : ℝ :=
  NumericalAnalysis.DiscontinuousGalerkin.nodalExpansion2D (refGLNodes k) (refGLNodes k)
    (fun p ↦ c p.1 p.2) (PM.xMesh.refCoord i x) (PM.vMesh.refCoord j v)
theorem nodalCellPoly_def : nodalCellPoly PM i j c = fun x v ↦ nodalCellPoly PM i j c x v := rfl
@[simp, grind =] theorem nodalCellPoly_apply (x v : ℝ) : nodalCellPoly PM i j c x v =
    ∑ ig : Fin (k + 1), ∑ jg : Fin (k + 1), c ig jg *
      ((lagrange1D k ig).eval (PM.xMesh.refCoord i x) *
        (lagrange1D k jg).eval (PM.vMesh.refCoord j v)) := by
  dsimp only [nodalCellPoly]
  rw [NumericalAnalysis.DiscontinuousGalerkin.nodalExpansion2D_apply, Fintype.sum_prod_type]
  simp [lagrange1D_def]
theorem nodalCellPoly_node (ig jg : Fin (k + 1)) :
    nodalCellPoly PM i j c (PM.xMesh.physNode k i ig) (PM.vMesh.physNode k j jg) = c ig jg := by
  rw [nodalCellPoly_apply]; simp_rw [PM.xMesh.refCoord_physNode, PM.vMesh.refCoord_physNode,
    ← mul_assoc, sum_mul_lagrange1D_basis jg]
  exact sum_mul_lagrange1D_basis ig (fun ig' ↦ c ig' jg)
end CellPoly

section Traces
variable (k : ℕ) (u : Fin (k + 1) → ℝ) (c : ℝ)
/-- Right cell boundary trace `u^-(1/2)` on the reference cell. -/
@[expose] noncomputable def cellTraceRight : ℝ :=
  ∑ ig : Fin (k + 1), u ig * (lagrange1D k ig).eval (1 / 2)
theorem cellTraceRight_def : cellTraceRight k = fun u ↦ cellTraceRight k u := rfl
@[simp, grind =] theorem cellTraceRight_apply :
    cellTraceRight k u = ∑ ig : Fin (k + 1), u ig * (lagrange1D k ig).eval (1 / 2) := rfl
/-- Left cell boundary trace `u^+(-1/2)` on the reference cell. -/
@[expose] noncomputable def cellTraceLeft : ℝ :=
  ∑ ig : Fin (k + 1), u ig * (lagrange1D k ig).eval (-1 / 2)
theorem cellTraceLeft_def : cellTraceLeft k = fun u ↦ cellTraceLeft k u := rfl
@[simp, grind =] theorem cellTraceLeft_apply :
    cellTraceLeft k u = ∑ ig : Fin (k + 1), u ig * (lagrange1D k ig).eval (-1 / 2) := rfl
theorem cellTraceRight_const : cellTraceRight k (fun _ ↦ c) = c := by
  rw [cellTraceRight_apply, ← Finset.mul_sum, sum_lagrange1D_eval, mul_one]
theorem cellTraceLeft_const : cellTraceLeft k (fun _ ↦ c) = c := by
  rw [cellTraceLeft_apply, ← Finset.mul_sum, sum_lagrange1D_eval, mul_one]
end Traces

section CellPolySpace
variable {k : ℕ} (PM : PhaseMesh1D1V k) (i : Fin PM.xMesh.numCells) (j : Fin PM.vMesh.numCells)
  (c : Fin (k + 1) → Fin (k + 1) → ℝ)

private theorem natDeg_aff_coord (M : GridPartition1D) (m : Fin M.numCells) :
    (C (-M.cellCenter m / M.cellWidth m) + C (M.cellWidth m)⁻¹ * X).natDegree ≤ 1 :=
  GridPartition1D.natDeg_aff_le _ _

/-- Each `nodalCellPoly` lies in `Q^k(I_{ij})`: polynomial of degree `\le k` in `x` (for fixed `v`)
and of degree `\le k` in `v` (for fixed `x`, `\eqref{eq:DiscreteSpace}`). -/
theorem nodalCellPoly_mem_degreeLE_x (v : ℝ) :
    ∃ p : ℝ[X], p ∈ Polynomial.degreeLE ℝ k ∧ ∀ x, p.eval x = nodalCellPoly PM i j c x v := by
  let aff := C (-PM.xMesh.cellCenter i / PM.xMesh.cellWidth i) + C (PM.xMesh.cellWidth i)⁻¹ * X
  refine ⟨∑ ig : Fin (k + 1), ∑ jg : Fin (k + 1),
      C (c ig jg * (lagrange1D k jg).eval (PM.vMesh.refCoord j v)) *
        (lagrange1D k ig).comp aff, ?_, fun x ↦ ?_⟩
  · refine Submodule.sum_mem _ fun ig _ ↦ Submodule.sum_mem _ fun jg _ ↦ ?_
    rw [Polynomial.mem_degreeLE]
    exact Polynomial.degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans
      ((natDegree_comp_le.trans (Nat.mul_le_mul_left _ (natDeg_aff_coord PM.xMesh i))).trans
        (by simpa using natDegree_lagrange1D_le k ig)))
  · simp only [nodalCellPoly_apply, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_comp,
      eval_add, eval_X, aff, GridPartition1D.refCoord_apply]
    refine Finset.sum_congr rfl fun ig _ ↦ Finset.sum_congr rfl fun jg _ ↦ ?_
    ring

theorem nodalCellPoly_mem_degreeLE_v (x : ℝ) :
    ∃ p : ℝ[X], p ∈ Polynomial.degreeLE ℝ k ∧ ∀ v, p.eval v = nodalCellPoly PM i j c x v := by
  let aff := C (-PM.vMesh.cellCenter j / PM.vMesh.cellWidth j) + C (PM.vMesh.cellWidth j)⁻¹ * X
  refine ⟨∑ ig : Fin (k + 1), ∑ jg : Fin (k + 1),
      C (c ig jg * (lagrange1D k ig).eval (PM.xMesh.refCoord i x)) *
        (lagrange1D k jg).comp aff, ?_, fun v ↦ ?_⟩
  · refine Submodule.sum_mem _ fun ig _ ↦ Submodule.sum_mem _ fun jg _ ↦ ?_
    rw [Polynomial.mem_degreeLE]
    exact Polynomial.degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans
      ((natDegree_comp_le.trans (Nat.mul_le_mul_left _ (natDeg_aff_coord PM.vMesh j))).trans
        (by simpa using natDegree_lagrange1D_le k jg)))
  · simp only [nodalCellPoly_apply, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_comp,
      eval_add, eval_X, aff, GridPartition1D.refCoord_apply]
    refine Finset.sum_congr rfl fun ig _ ↦ Finset.sum_congr rfl fun jg _ ↦ ?_
    ring

private theorem continuous_poly (p : ℝ[X]) : Continuous fun t ↦ p.eval t :=
  continuous_iff_continuousAt.mpr fun t ↦ (p.hasDerivAt t).continuousAt

/-- One-sided trace limits `p_{i-1/2, v}^+` and `p_{i+1/2, v}^-` (`algorithm.tex:73-74`). -/
theorem tendsto_nodalCellPoly_left (v : ℝ) :
    Filter.Tendsto (fun x ↦ nodalCellPoly PM i j c x v) (nhdsWithin (PM.xMesh.cellLeft i)
        (Set.Ioi (PM.xMesh.cellLeft i)))
      (nhds (∑ jg : Fin (k + 1),
        cellTraceLeft k (fun ig ↦ c ig jg) *
          (lagrange1D k jg).eval (PM.vMesh.refCoord j v))) := by
  obtain ⟨p, _, hp⟩ := nodalCellPoly_mem_degreeLE_x PM i j c v
  simp_rw [← hp]
  have hlim : Filter.Tendsto (fun x ↦ p.eval x)
      (nhdsWithin (PM.xMesh.cellLeft i) (Set.Ioi (PM.xMesh.cellLeft i)))
      (nhds (p.eval (PM.xMesh.cellLeft i))) :=
    (continuous_poly p).continuousWithinAt
  rw [hp, nodalCellPoly_apply, PM.xMesh.refCoord_cellLeft, Finset.sum_comm] at hlim
  convert hlim using 2
  refine Finset.sum_congr rfl fun jg _ ↦ ?_
  rw [cellTraceLeft_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ig _ ↦ by ring

theorem tendsto_nodalCellPoly_right (v : ℝ) :
    Filter.Tendsto (fun x ↦ nodalCellPoly PM i j c x v) (nhdsWithin (PM.xMesh.cellRight i)
        (Set.Iio (PM.xMesh.cellRight i)))
      (nhds (∑ jg : Fin (k + 1),
        cellTraceRight k (fun ig ↦ c ig jg) *
          (lagrange1D k jg).eval (PM.vMesh.refCoord j v))) := by
  obtain ⟨p, _, hp⟩ := nodalCellPoly_mem_degreeLE_x PM i j c v
  simp_rw [← hp]
  have hlim : Filter.Tendsto (fun x ↦ p.eval x)
      (nhdsWithin (PM.xMesh.cellRight i) (Set.Iio (PM.xMesh.cellRight i)))
      (nhds (p.eval (PM.xMesh.cellRight i))) :=
    (continuous_poly p).continuousWithinAt
  rw [hp, nodalCellPoly_apply, PM.xMesh.refCoord_cellRight, Finset.sum_comm] at hlim
  convert hlim using 2
  refine Finset.sum_congr rfl fun jg _ ↦ ?_
  rw [cellTraceRight_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ig _ ↦ by ring

end CellPolySpace

private theorem intble_poly_lag (M : GridPartition1D) (k : ℕ) (m : Fin M.numCells)
    (p : ℝ[X]) (ig : Fin (k + 1)) (a b c : ℝ) :
    IntervalIntegrable (fun t ↦ c * (p.eval t * (lagrange1D k ig).eval (M.refCoord m t)))
      MeasureTheory.volume a b :=
  (((continuous_poly p).mul ((continuous_poly _).comp
    ((continuous_id.sub continuous_const).div_const _))).intervalIntegrable a b).const_mul c
private noncomputable def affInv (M : GridPartition1D) (m : Fin M.numCells) : ℝ[X] :=
  C (-M.cellCenter m / M.cellWidth m) + C (M.cellWidth m)⁻¹ * X
private theorem eval_affInv (M : GridPartition1D) (m : Fin M.numCells) (t : ℝ) :
    (affInv M m).eval t = M.refCoord m t := by
  simp only [affInv, eval_add, eval_C, eval_mul, eval_X, M.refCoord_apply]; ring
private theorem natDeg_comp_affInv_le (M : GridPartition1D) (m : Fin M.numCells) (p : ℝ[X]) :
    (p.comp (affInv M m)).natDegree ≤ p.natDegree :=
  (natDegree_comp_le.trans (Nat.mul_le_mul_left _ (GridPartition1D.natDeg_aff_le _ _))).trans
    (by simp)
private theorem exact_phys_poly_lagrange_mul (M : GridPartition1D) (k : ℕ) (m : Fin M.numCells)
    {q : ℝ[X]} (hq : q.natDegree ≤ k + 1) (jg : Fin (k + 1)) :
    ∫ t in (M.cellLeft m)..(M.cellRight m), q.eval t * (lagrange1D k jg).eval (M.refCoord m t) =
      M.cellWidth m * refGLWeights k jg * q.eval (M.physNode k m jg) := by
  have h1 := natDegree_lagrange1D_le k jg
  have hp : (q * (lagrange1D k jg).comp (affInv M m)).natDegree ≤ 2 * k + 1 :=
    natDegree_mul_le.trans ((Nat.add_le_add hq (natDeg_comp_affInv_le M m _)).trans (by omega))
  simp_rw [show ∀ t, q.eval t * (lagrange1D k jg).eval (M.refCoord m t) =
      (q * (lagrange1D k jg).comp (affInv M m)).eval t from fun _ ↦ by
    simp [eval_mul, eval_comp, eval_affInv]]
  rw [← M.exact_quadrature_cell k m hp]
  simp_rw [eval_mul, eval_comp, eval_affInv, M.refCoord_physNode, M.physWeight_apply, mul_assoc]
  exact (Finset.sum_eq_single jg (fun _ _ hne ↦ by simp only [lagrange1D_eval_node, hne.symm,
    ↓reduceIte, mul_zero]) fun h ↦ absurd (Finset.mem_univ jg) h).trans
    (by simp only [lagrange1D_eval_node, ↓reduceIte]; ring)
private theorem exact_phys_boundary_diff (M : GridPartition1D) (k : ℕ) (m : Fin M.numCells)
    {w fT fB : ℝ[X]} (hw : w.natDegree ≤ 1) (hT : fT.natDegree ≤ k)
    (hB : fB.natDegree ≤ k) (cT cB : ℝ) (jg : Fin (k + 1)) :
    ∫ t in (M.cellLeft m)..(M.cellRight m),
      w.eval t * (fT.eval t * (cT * (lagrange1D k jg).eval (M.refCoord m t)) -
        fB.eval t * (cB * (lagrange1D k jg).eval (M.refCoord m t))) =
      M.cellWidth m * refGLWeights k jg * w.eval (M.physNode k m jg) *
        (fT.eval (M.physNode k m jg) * cT - fB.eval (M.physNode k m jg) * cB) := by
  let q := w * (fT * C cT - fB * C cB)
  have hq : q.natDegree ≤ k + 1 := natDegree_mul_le.trans ((Nat.add_le_add hw
    ((natDegree_sub_le _ _).trans (max_le ((natDegree_mul_C_le _ _).trans hT)
      ((natDegree_mul_C_le _ _).trans hB)))).trans (by omega))
  simp_rw [show ∀ t, w.eval t * (fT.eval t * (cT * (lagrange1D k jg).eval (M.refCoord m t)) -
      fB.eval t * (cB * (lagrange1D k jg).eval (M.refCoord m t))) =
      q.eval t * (lagrange1D k jg).eval (M.refCoord m t) from fun _ ↦ by
    simp only [q, eval_mul, eval_sub, eval_C]; ring]
  rw [exact_phys_poly_lagrange_mul M k m hq jg]
  simp only [q, eval_mul, eval_sub, eval_C]; ring
private theorem integral_rect_poly_lagrange {k : ℕ} (PM : PhaseMesh1D1V k)
    (i : Fin PM.xMesh.numCells) (j : Fin PM.vMesh.numCells)
    (c : Fin (k + 1) → Fin (k + 1) → ℝ) {pX pV : ℝ[X]}
    (hpX : pX.natDegree ≤ k + 1) (hpV : pV.natDegree ≤ k + 1) :
    ∫ v in (PM.vMesh.cellLeft j)..(PM.vMesh.cellRight j),
      ∫ x in (PM.xMesh.cellLeft i)..(PM.xMesh.cellRight i),
        nodalCellPoly PM i j c x v * (pX.eval x * pV.eval v) =
      PM.xMesh.cellWidth i * PM.vMesh.cellWidth j * ∑ ig' : Fin (k + 1), ∑ jg' : Fin (k + 1),
        c ig' jg' * (refGLWeights k ig' * pX.eval (PM.xMesh.physNode k i ig')) *
          (refGLWeights k jg' * pV.eval (PM.vMesh.physNode k j jg')) := by
  have hx : ∀ v, ∫ x in (PM.xMesh.cellLeft i)..(PM.xMesh.cellRight i),
      nodalCellPoly PM i j c x v * (pX.eval x * pV.eval v) = ∑ p : Fin (k + 1) × Fin (k + 1),
        (c p.1 p.2 * (PM.xMesh.cellWidth i * refGLWeights k p.1 *
          pX.eval (PM.xMesh.physNode k i p.1))) *
          (pV.eval v * (lagrange1D k p.2).eval (PM.vMesh.refCoord j v)) := fun v ↦ by
    simp_rw [show ∀ x, nodalCellPoly PM i j c x v * (pX.eval x * pV.eval v) =
        ∑ p : Fin (k + 1) × Fin (k + 1), (c p.1 p.2 * (pV.eval v *
          (lagrange1D k p.2).eval (PM.vMesh.refCoord j v))) *
          (pX.eval x * (lagrange1D k p.1).eval (PM.xMesh.refCoord i x)) from fun x ↦ by
      rw [nodalCellPoly_apply, Finset.sum_mul, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    rw [intervalIntegral.integral_finsetSum fun p _ ↦ intble_poly_lag PM.xMesh k i pX p.1 _ _ _]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [intervalIntegral.integral_const_mul, exact_phys_poly_lagrange_mul PM.xMesh k i hpX]
      ring
  simp_rw [hx]; rw [intervalIntegral.integral_finsetSum fun p _ ↦
    intble_poly_lag PM.vMesh k j pV p.2 _ _ _, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [intervalIntegral.integral_const_mul, exact_phys_poly_lagrange_mul PM.vMesh k j hpV]
      ring

section UpwindOps
variable (k : ℕ) (h : ℝ) (u uL uC uR : Fin (k + 1) → ℝ) (fL fR c : ℝ) (ig : Fin (k + 1))
/-- 1D cell DG residual on the reference element. -/
@[expose] noncomputable def nodalRes1D : ℝ := ∑ ig'' : Fin (k + 1), refGLWeights k ig'' *
  (lagrange1D k ig).derivative.eval (refGLNodes k ig'') * u ig'' -
  fR * (lagrange1D k ig).eval (1 / 2) + fL * (lagrange1D k ig).eval (-1 / 2)
theorem nodalRes1D_def : nodalRes1D k u fL fR = fun ig ↦ nodalRes1D k u fL fR ig := rfl
@[simp, grind =] theorem nodalRes1D_apply : nodalRes1D k u fL fR ig = ∑ ig'' : Fin (k + 1),
    refGLWeights k ig'' * (lagrange1D k ig).derivative.eval (refGLNodes k ig'') * u ig'' -
    fR * (lagrange1D k ig).eval (1 / 2) + fL * (lagrange1D k ig).eval (-1 / 2) := rfl
/-- Upwind nodal DG `-\partial_x` operator for positive transport velocity. -/
@[expose] noncomputable def upwindNegDivPos : ℝ :=
  (1 / (refGLWeights k ig * h)) * nodalRes1D k uC (cellTraceRight k uL) (cellTraceRight k uC) ig
theorem upwindNegDivPos_def :
    upwindNegDivPos k h uL uC = fun ig ↦ upwindNegDivPos k h uL uC ig := rfl
@[simp, grind =] theorem upwindNegDivPos_apply : upwindNegDivPos k h uL uC ig =
    (1 / (refGLWeights k ig * h)) *
      nodalRes1D k uC (cellTraceRight k uL) (cellTraceRight k uC) ig := rfl
/-- Upwind nodal DG `-\partial_x` operator for negative transport velocity. -/
@[expose] noncomputable def upwindNegDivNeg : ℝ :=
  (1 / (refGLWeights k ig * h)) * nodalRes1D k uC (cellTraceLeft k uC) (cellTraceLeft k uR) ig
theorem upwindNegDivNeg_def :
    upwindNegDivNeg k h uC uR = fun ig ↦ upwindNegDivNeg k h uC uR ig := rfl
@[simp, grind =] theorem upwindNegDivNeg_apply : upwindNegDivNeg k h uC uR ig =
    (1 / (refGLWeights k ig * h)) *
      nodalRes1D k uC (cellTraceLeft k uC) (cellTraceLeft k uR) ig := rfl
/-- Upwind nodal DG `+\partial_x` operator for positive transport velocity. -/
@[expose] noncomputable def upwindDerivPos : ℝ := -upwindNegDivPos k h uL uC ig
theorem upwindDerivPos_def :
    upwindDerivPos k h uL uC = fun ig ↦ -upwindNegDivPos k h uL uC ig := rfl
@[simp, grind =] theorem upwindDerivPos_apply :
    upwindDerivPos k h uL uC ig = -upwindNegDivPos k h uL uC ig := rfl
/-- Upwind nodal DG `+\partial_x` operator for negative transport velocity. -/
@[expose] noncomputable def upwindDerivNeg : ℝ := -upwindNegDivNeg k h uC uR ig
theorem upwindDerivNeg_def :
    upwindDerivNeg k h uC uR = fun ig ↦ -upwindNegDivNeg k h uC uR ig := rfl
@[simp, grind =] theorem upwindDerivNeg_apply :
    upwindDerivNeg k h uC uR ig = -upwindNegDivNeg k h uC uR ig := rfl
private theorem nodalRes1D_const : nodalRes1D k (fun _ ↦ c) c c ig = 0 := by
  have h1 := natDegree_lagrange1D_le k ig; have h2 := natDegree_derivative_le (lagrange1D k ig)
  have hder : ∑ ig'' : Fin (k + 1), refGLWeights k ig'' *
      (lagrange1D k ig).derivative.eval (refGLNodes k ig'') =
      (lagrange1D k ig).eval (1 / 2) - (lagrange1D k ig).eval (-1 / 2) := by
    rw [exact_refGL k (by omega)]; exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (lagrange1D k ig).hasDerivAt x) ((continuous_poly _).intervalIntegrable _ _)
  rw [nodalRes1D_apply, show ∑ ig'' : Fin (k + 1), refGLWeights k ig'' *
      (lagrange1D k ig).derivative.eval (refGLNodes k ig'') * c =
      ((lagrange1D k ig).eval (1 / 2) - (lagrange1D k ig).eval (-1 / 2)) * c by
    rw [← Finset.sum_mul, hder]]; ring
/-- Constant annihilation and SBP cell-integral flux-difference identities. -/
theorem upwindNegDivPos_const : upwindNegDivPos k h (fun _ ↦ c) (fun _ ↦ c) ig = 0 := by
  rw [upwindNegDivPos_apply, cellTraceRight_const, nodalRes1D_const, mul_zero]
theorem upwindNegDivNeg_const : upwindNegDivNeg k h (fun _ ↦ c) (fun _ ↦ c) ig = 0 := by
  rw [upwindNegDivNeg_apply, cellTraceLeft_const, nodalRes1D_const, mul_zero]
private theorem sum_weighted_nodalDiv1D (hh : h ≠ 0) :
    ∑ ig : Fin (k + 1), (h * refGLWeights k ig) *
      ((1 / (refGLWeights k ig * h)) * nodalRes1D k u fL fR ig) = -(fR - fL) := by
  simp_rw [show ∀ ig, (h * refGLWeights k ig) *
      ((1 / (refGLWeights k ig * h)) * nodalRes1D k u fL fR ig) = nodalRes1D k u fL fR ig from
    fun ig ↦ by have hw := (refGLWeights_pos k ig).ne'; field_simp [hw, hh],
    nodalRes1D_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hvol : ∑ ig : Fin (k + 1), ∑ ig'' : Fin (k + 1), refGLWeights k ig'' *
      (lagrange1D k ig).derivative.eval (refGLNodes k ig'') * u ig'' = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun ig'' _ ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum, show ∀ x, ∑ ig : Fin (k + 1),
          (lagrange1D k ig).derivative.eval x * u ig'' =
          (∑ ig : Fin (k + 1), (lagrange1D k ig).derivative.eval x) * u ig'' from
        fun _ ↦ (Finset.sum_mul _ _ _).symm, sum_lagrange1D_derivative_eval, zero_mul, mul_zero]
  rw [hvol, ← Finset.mul_sum, ← Finset.mul_sum, sum_lagrange1D_eval, sum_lagrange1D_eval]
  ring
end UpwindOps

theorem sum_weighted_upwindNegDivPos (k : ℕ) {h : ℝ} (hh : h ≠ 0)
    (uL uC : Fin (k + 1) → ℝ) : ∑ ig : Fin (k + 1),
      (h * refGLWeights k ig) * upwindNegDivPos k h uL uC ig =
        -(cellTraceRight k uC - cellTraceRight k uL) := by
  simp_rw [upwindNegDivPos_apply]; exact sum_weighted_nodalDiv1D k h uC _ _ hh
theorem sum_weighted_upwindNegDivNeg (k : ℕ) {h : ℝ} (hh : h ≠ 0)
    (uC uR : Fin (k + 1) → ℝ) : ∑ ig : Fin (k + 1),
      (h * refGLWeights k ig) * upwindNegDivNeg k h uC uR ig =
        -(cellTraceLeft k uR - cellTraceLeft k uC) := by
  simp_rw [upwindNegDivNeg_apply]; exact sum_weighted_nodalDiv1D k h uC _ _ hh

/-- Volume derivative sum in `nodalRes1D` expressed directly via `diffMatrix1D` from
`PaperLib.NumericalAnalysis.DiscontinuousGalerkin.NodalAdvection`. -/
theorem nodalRes1D_eq_diffMatrix1D (k : ℕ) (u : Fin (k + 1) → ℝ) (fL fR : ℝ)
    (ig : Fin (k + 1)) :
    nodalRes1D k u fL fR ig =
      ∑ ig'' : Fin (k + 1),
        refGLWeights k ig'' *
          NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D (refGLNodes k) ig'' ig *
          u ig'' -
        fR * (lagrange1D k ig).eval (1 / 2) +
        fL * (lagrange1D k ig).eval (-1 / 2) := by
  simp only [nodalRes1D_apply, NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D_apply,
    lagrange1D_def]

/-- Physical-cell scaling linking `diffMatrix1D` on `M.physNode k i` to `upwindNegDivPos` via
`diffMatrix1D_affine`. -/
theorem upwindNegDivPos_eq_phys_diffMatrix1D (M : GridPartition1D) (k : ℕ) (i : Fin M.numCells)
    (uL uC : Fin (k + 1) → ℝ) (ig : Fin (k + 1)) :
    upwindNegDivPos k (M.cellWidth i) uL uC ig =
      (refGLWeights k ig)⁻¹ *
        ((∑ ig'' : Fin (k + 1),
            refGLWeights k ig'' *
              NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D (M.physNode k i) ig'' ig *
              uC ig'') -
          (M.cellWidth i)⁻¹ *
            (cellTraceRight k uC * (lagrange1D k ig).eval (1 / 2) -
              cellTraceRight k uL * (lagrange1D k ig).eval (-1 / 2))) := by
  have hw := M.cellWidth_ne_zero i
  have haff : NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D (M.physNode k i) =
      (M.cellWidth i)⁻¹ •
        NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D (refGLNodes k) := by
    simpa [GridPartition1D.physNode_def] using
      NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D_affine (refGLNodes k) hw
        (t₀ := M.cellCenter i)
  rw [upwindNegDivPos_apply, nodalRes1D_eq_diffMatrix1D, haff]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hsum : ∑ ig'' : Fin (k + 1),
      refGLWeights k ig'' *
        ((M.cellWidth i)⁻¹ *
          NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D (refGLNodes k) ig'' ig) *
        uC ig'' =
      (M.cellWidth i)⁻¹ *
        ∑ ig'' : Fin (k + 1),
          refGLWeights k ig'' *
            NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D (refGLNodes k) ig'' ig *
            uC ig'' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  ring

section PeriodicOps
variable (M : GridPartition1D) (k : ℕ) (u Fp Fm : Fin M.numCells → Fin (k + 1) → ℝ)
  (i : Fin M.numCells) (ig : Fin (k + 1))
/-- Periodic global 1D upwind `-\partial_x` operator for positive velocity. -/
@[expose] noncomputable def periodicNegDivPos : ℝ :=
  upwindNegDivPos k (M.cellWidth i) (u (i - 1)) (u i) ig
theorem periodicNegDivPos_def :
    periodicNegDivPos M k u = fun i ig ↦ periodicNegDivPos M k u i ig := rfl
@[simp, grind =] theorem periodicNegDivPos_apply : periodicNegDivPos M k u i ig =
    upwindNegDivPos k (M.cellWidth i) (u (i - 1)) (u i) ig := rfl
/-- Periodic global 1D upwind `-\partial_x` operator for negative velocity. -/
@[expose] noncomputable def periodicNegDivNeg : ℝ :=
  upwindNegDivNeg k (M.cellWidth i) (u i) (u (i + 1)) ig
theorem periodicNegDivNeg_def :
    periodicNegDivNeg M k u = fun i ig ↦ periodicNegDivNeg M k u i ig := rfl
@[simp, grind =] theorem periodicNegDivNeg_apply : periodicNegDivNeg M k u i ig =
    upwindNegDivNeg k (M.cellWidth i) (u i) (u (i + 1)) ig := rfl
theorem sum_periodicNegDivPos_eq_zero : ∑ i : Fin M.numCells, ∑ ig : Fin (k + 1),
    M.physWeight k i ig * periodicNegDivPos M k u i ig = 0 := by
  simp_rw [show ∀ i, ∑ ig : Fin (k + 1), M.physWeight k i ig * periodicNegDivPos M k u i ig =
      cellTraceRight k (u (i - 1)) - cellTraceRight k (u i) from fun i ↦ by
    simp_rw [GridPartition1D.physWeight_apply, periodicNegDivPos_apply]
    rw [sum_weighted_upwindNegDivPos k (M.cellWidth_ne_zero i), neg_sub], Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.subRight (1 : Fin M.numCells))
    fun i ↦ cellTraceRight k (u i))
theorem sum_periodicNegDivNeg_eq_zero : ∑ i : Fin M.numCells, ∑ ig : Fin (k + 1),
    M.physWeight k i ig * periodicNegDivNeg M k u i ig = 0 := by
  simp_rw [show ∀ i, ∑ ig : Fin (k + 1), M.physWeight k i ig * periodicNegDivNeg M k u i ig =
      cellTraceLeft k (u i) - cellTraceLeft k (u (i + 1)) from fun i ↦ by
    simp_rw [GridPartition1D.physWeight_apply, periodicNegDivNeg_apply]
    rw [sum_weighted_upwindNegDivNeg k (M.cellWidth_ne_zero i), neg_sub], Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin M.numCells))
    fun i ↦ cellTraceLeft k (u i)).symm
theorem sum_periodicNegDiv_add_eq_zero : ∑ i : Fin M.numCells, ∑ ig : Fin (k + 1),
    M.physWeight k i ig *
      (periodicNegDivPos M k Fp i ig + periodicNegDivNeg M k Fm i ig) = 0 := by
  simp_rw [mul_add, Finset.sum_add_distrib, sum_periodicNegDivPos_eq_zero,
    sum_periodicNegDivNeg_eq_zero, add_zero]
end PeriodicOps

section CellEquiv
variable {k : ℕ} (PM : PhaseMesh1D1V k) (i : Fin PM.xMesh.numCells) (j : Fin PM.vMesh.numCells)
open GridPartition1D
section RepairedRHS
variable (fL fC fR fB fT : Fin (k + 1) → Fin (k + 1) → ℝ) (E_x : Fin (k + 1) → ℝ)
/-- Repaired upwind nodal DG RHS on cell `(i, j)`. -/
@[expose] noncomputable def repairedDG1RHS (ig jg : Fin (k + 1)) : ℝ :=
  max (physNode PM.vMesh k j jg) 0 * upwindNegDivPos k (cellWidth PM.xMesh i)
      (fun ig' ↦ fL ig' jg) (fun ig' ↦ fC ig' jg) ig +
    min (physNode PM.vMesh k j jg) 0 * upwindNegDivNeg k (cellWidth PM.xMesh i)
      (fun ig' ↦ fC ig' jg) (fun ig' ↦ fR ig' jg) ig +
    max (E_x ig) 0 * upwindNegDivPos k (cellWidth PM.vMesh j) (fB ig) (fC ig) jg +
    min (E_x ig) 0 * upwindNegDivNeg k (cellWidth PM.vMesh j) (fC ig) (fT ig) jg
theorem repairedDG1RHS_def : repairedDG1RHS PM i j fL fC fR fB fT E_x =
    fun ig jg ↦ repairedDG1RHS PM i j fL fC fR fB fT E_x ig jg := rfl
@[simp, grind =] theorem repairedDG1RHS_apply (ig jg : Fin (k + 1)) :
    repairedDG1RHS PM i j fL fC fR fB fT E_x ig jg =
      max (physNode PM.vMesh k j jg) 0 * upwindNegDivPos k (cellWidth PM.xMesh i)
          (fun ig' ↦ fL ig' jg) (fun ig' ↦ fC ig' jg) ig +
        min (physNode PM.vMesh k j jg) 0 * upwindNegDivNeg k (cellWidth PM.xMesh i)
          (fun ig' ↦ fC ig' jg) (fun ig' ↦ fR ig' jg) ig +
        max (E_x ig) 0 * upwindNegDivPos k (cellWidth PM.vMesh j) (fB ig) (fC ig) jg +
        min (E_x ig) 0 * upwindNegDivNeg k (cellWidth PM.vMesh j) (fC ig) (fT ig) jg := rfl
end RepairedRHS

private noncomputable def scaledDerivLag (M : GridPartition1D) (m : Fin M.numCells)
    (g : Fin (k + 1)) : ℝ[X] := C (cellWidth M m)⁻¹ * (lagrange1D k g).derivative.comp (affInv M m)
private theorem deg_scaledDerivLag (M : GridPartition1D) (m : Fin M.numCells)
    (g : Fin (k + 1)) : (scaledDerivLag M m g).natDegree ≤ k + 1 :=
  (natDegree_C_mul_le _ _).trans (((natDeg_comp_affInv_le M m _).trans
    ((natDegree_derivative_le _).trans (tsub_le_self.trans
      (natDegree_lagrange1D_le k g)))).trans (Nat.le_succ k))

private theorem rect_deriv_x (fC : Fin (k + 1) → Fin (k + 1) → ℝ) (ig jg : Fin (k + 1)) :
    ∫ v in (cellLeft PM.vMesh j)..(cellRight PM.vMesh j),
      ∫ x in (cellLeft PM.xMesh i)..(cellRight PM.xMesh i), v * nodalCellPoly PM i j fC x v *
        ((cellWidth PM.xMesh i)⁻¹ * (lagrange1D k ig).derivative.eval (refCoord PM.xMesh i x) *
          (lagrange1D k jg).eval (refCoord PM.vMesh j v)) =
      cellWidth PM.vMesh j * refGLWeights k jg * physNode PM.vMesh k j jg *
        ∑ ig'' : Fin (k + 1), refGLWeights k ig'' *
          (lagrange1D k ig).derivative.eval (refGLNodes k ig'') * fC ig'' jg := by
  let lv := (lagrange1D k jg).comp (affInv PM.vMesh j)
  have hlv := (natDeg_comp_affInv_le PM.vMesh j _).trans (natDegree_lagrange1D_le k jg)
  have hXv : (X * lv).natDegree ≤ k + 1 :=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_X_le hlv).trans (by omega))
  simp_rw [show ∀ v x, v * nodalCellPoly PM i j fC x v * ((cellWidth PM.xMesh i)⁻¹ *
      (lagrange1D k ig).derivative.eval (refCoord PM.xMesh i x) *
      (lagrange1D k jg).eval (refCoord PM.vMesh j v)) = nodalCellPoly PM i j fC x v *
      ((scaledDerivLag PM.xMesh i ig).eval x * (X * lv).eval v) from fun _ _ ↦ by
    simp only [scaledDerivLag, lv, eval_mul, eval_C, eval_X, eval_comp, eval_affInv]; ring]
  rw [integral_rect_poly_lagrange PM i j fC (deg_scaledDerivLag PM.xMesh i ig) hXv]
  simp only [scaledDerivLag, lv, eval_mul, eval_C, eval_X, eval_comp, eval_affInv,
    refCoord_physNode, lagrange1D_eval_node, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ig'' _ ↦ by
    have hw := cellWidth_ne_zero PM.xMesh i
    rw [show PM.xMesh.cellWidth i * PM.vMesh.cellWidth j *
          (fC ig'' jg *
              (refGLWeights k ig'' *
                ((PM.xMesh.cellWidth i)⁻¹ *
                  (lagrange1D k ig).derivative.eval (refGLNodes k ig''))) *
            (refGLWeights k jg * PM.vMesh.physNode k j jg)) =
        (PM.xMesh.cellWidth i * (PM.xMesh.cellWidth i)⁻¹) *
          (PM.vMesh.cellWidth j * refGLWeights k jg * PM.vMesh.physNode k j jg *
            refGLWeights k ig'' * (lagrange1D k ig).derivative.eval (refGLNodes k ig'') *
            fC ig'' jg) by ring,
      mul_inv_cancel₀ hw, one_mul]; ring

private theorem rect_deriv_v (fC : Fin (k + 1) → Fin (k + 1) → ℝ) {E : ℝ[X]}
    (hE : E.natDegree ≤ 1) (ig jg : Fin (k + 1)) :
    ∫ v in (cellLeft PM.vMesh j)..(cellRight PM.vMesh j),
      ∫ x in (cellLeft PM.xMesh i)..(cellRight PM.xMesh i),
        E.eval x * nodalCellPoly PM i j fC x v * ((cellWidth PM.vMesh j)⁻¹ *
          (lagrange1D k ig).eval (refCoord PM.xMesh i x) *
          (lagrange1D k jg).derivative.eval (refCoord PM.vMesh j v)) =
      cellWidth PM.xMesh i * refGLWeights k ig * E.eval (physNode PM.xMesh k i ig) *
        ∑ jg'' : Fin (k + 1), refGLWeights k jg'' *
          (lagrange1D k jg).derivative.eval (refGLNodes k jg'') * fC ig jg'' := by
  let lx := (lagrange1D k ig).comp (affInv PM.xMesh i)
  have hlx := (natDeg_comp_affInv_le PM.xMesh i _).trans (natDegree_lagrange1D_le k ig)
  have hEx : (E * lx).natDegree ≤ k + 1 :=
    natDegree_mul_le.trans ((Nat.add_le_add hE hlx).trans (by omega))
  simp_rw [show ∀ v x, E.eval x * nodalCellPoly PM i j fC x v * ((cellWidth PM.vMesh j)⁻¹ *
      (lagrange1D k ig).eval (refCoord PM.xMesh i x) *
      (lagrange1D k jg).derivative.eval (refCoord PM.vMesh j v)) = nodalCellPoly PM i j fC x v *
      ((E * lx).eval x * (scaledDerivLag PM.vMesh j jg).eval v) from fun _ _ ↦ by
    simp only [scaledDerivLag, lx, eval_mul, eval_C, eval_comp, eval_affInv]; ring]
  rw [integral_rect_poly_lagrange PM i j fC hEx (deg_scaledDerivLag PM.vMesh j jg), Finset.mul_sum]
  simp only [scaledDerivLag, lx, eval_mul, eval_C, eval_comp, eval_affInv, refCoord_physNode,
    lagrange1D_eval_node, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun jg'' _ ↦ by
    have hw := cellWidth_ne_zero PM.vMesh j
    rw [show PM.xMesh.cellWidth i * PM.vMesh.cellWidth j *
          (fC ig jg'' * (refGLWeights k ig * E.eval (PM.xMesh.physNode k i ig)) *
            (refGLWeights k jg'' *
              ((PM.vMesh.cellWidth j)⁻¹ *
                (lagrange1D k jg).derivative.eval (refGLNodes k jg'')))) =
        (PM.vMesh.cellWidth j * (PM.vMesh.cellWidth j)⁻¹) *
          (PM.xMesh.cellWidth i * refGLWeights k ig * E.eval (PM.xMesh.physNode k i ig) *
            refGLWeights k jg'' * (lagrange1D k jg).derivative.eval (refGLNodes k jg'') *
            fC ig jg'') by ring,
      mul_inv_cancel₀ hw, one_mul]; ring

/-- Exact equivalence between weak DG and nodal quadrature form. -/
theorem weakDG_iff_nodalDG0 (dfdt fC : Fin (k + 1) → Fin (k + 1) → ℝ)
    {E fhatR fhatL fhatT fhatB : ℝ[X]} (hE : E.natDegree ≤ 1) (hR : fhatR.natDegree ≤ k)
    (hL : fhatL.natDegree ≤ k) (hT : fhatT.natDegree ≤ k) (hB : fhatB.natDegree ≤ k)
    (ig jg : Fin (k + 1)) :
    ((∫ v in (cellLeft PM.vMesh j)..(cellRight PM.vMesh j),
        ∫ x in (cellLeft PM.xMesh i)..(cellRight PM.xMesh i), nodalCellPoly PM i j dfdt x v *
          ((lagrange1D k ig).eval (refCoord PM.xMesh i x) *
            (lagrange1D k jg).eval (refCoord PM.vMesh j v))) =
      (∫ v in (cellLeft PM.vMesh j)..(cellRight PM.vMesh j),
        ∫ x in (cellLeft PM.xMesh i)..(cellRight PM.xMesh i), v * nodalCellPoly PM i j fC x v *
          ((cellWidth PM.xMesh i)⁻¹ *
            (lagrange1D k ig).derivative.eval (refCoord PM.xMesh i x) *
            (lagrange1D k jg).eval (refCoord PM.vMesh j v))) -
      (∫ v in (cellLeft PM.vMesh j)..(cellRight PM.vMesh j), v * (fhatR.eval v *
          ((lagrange1D k ig).eval (refCoord PM.xMesh i (cellRight PM.xMesh i)) *
            (lagrange1D k jg).eval (refCoord PM.vMesh j v)) -
        fhatL.eval v * ((lagrange1D k ig).eval (refCoord PM.xMesh i (cellLeft PM.xMesh i)) *
          (lagrange1D k jg).eval (refCoord PM.vMesh j v)))) +
      ((∫ v in (cellLeft PM.vMesh j)..(cellRight PM.vMesh j),
        ∫ x in (cellLeft PM.xMesh i)..(cellRight PM.xMesh i),
          E.eval x * nodalCellPoly PM i j fC x v * ((cellWidth PM.vMesh j)⁻¹ *
            (lagrange1D k ig).eval (refCoord PM.xMesh i x) *
            (lagrange1D k jg).derivative.eval (refCoord PM.vMesh j v))) -
      (∫ x in (cellLeft PM.xMesh i)..(cellRight PM.xMesh i), E.eval x * (fhatT.eval x *
          ((lagrange1D k ig).eval (refCoord PM.xMesh i x) *
            (lagrange1D k jg).eval (refCoord PM.vMesh j (cellRight PM.vMesh j))) -
        fhatB.eval x * ((lagrange1D k ig).eval (refCoord PM.xMesh i x) *
          (lagrange1D k jg).eval (refCoord PM.vMesh j (cellLeft PM.vMesh j))))))) ↔
      cellWidth PM.xMesh i * cellWidth PM.vMesh j * refGLWeights k ig * refGLWeights k jg *
          dfdt ig jg =
        cellWidth PM.vMesh j * refGLWeights k jg * physNode PM.vMesh k j jg *
          nodalRes1D k (fun ig' ↦ fC ig' jg) (fhatL.eval (physNode PM.vMesh k j jg))
            (fhatR.eval (physNode PM.vMesh k j jg)) ig +
        cellWidth PM.xMesh i * refGLWeights k ig * E.eval (physNode PM.xMesh k i ig) *
          nodalRes1D k (fC ig) (fhatB.eval (physNode PM.xMesh k i ig))
            (fhatT.eval (physNode PM.xMesh k i ig)) jg := by
  have hlx := ((natDeg_comp_affInv_le PM.xMesh i _).trans
    (natDegree_lagrange1D_le k ig)).trans (Nat.le_succ k)
  have hlv := ((natDeg_comp_affInv_le PM.vMesh j _).trans
    (natDegree_lagrange1D_le k jg)).trans (Nat.le_succ k)
  have hM : ∫ v in (cellLeft PM.vMesh j)..(cellRight PM.vMesh j),
      ∫ x in (cellLeft PM.xMesh i)..(cellRight PM.xMesh i), nodalCellPoly PM i j dfdt x v *
        ((lagrange1D k ig).eval (refCoord PM.xMesh i x) *
          (lagrange1D k jg).eval (refCoord PM.vMesh j v)) =
      cellWidth PM.xMesh i * cellWidth PM.vMesh j * refGLWeights k ig * refGLWeights k jg *
        dfdt ig jg := by
    simp_rw [← eval_affInv, ← eval_comp]; rw [integral_rect_poly_lagrange PM i j dfdt hlx hlv]
    simp only [eval_comp, eval_affInv, refCoord_physNode, lagrange1D_eval_node, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  have hXB := exact_phys_boundary_diff PM.vMesh k j natDegree_X_le hR hL
    ((lagrange1D k ig).eval (1 / 2)) ((lagrange1D k ig).eval (-1 / 2)) jg
  simp only [eval_X] at hXB
  have hVB := exact_phys_boundary_diff PM.xMesh k i hE hT hB
    ((lagrange1D k jg).eval (1 / 2)) ((lagrange1D k jg).eval (-1 / 2)) ig
  simp only [mul_comm ((lagrange1D k jg).eval _)] at hVB
  rw [hM, rect_deriv_x, rect_deriv_v PM i j fC hE]
  simp only [refCoord_cellRight, refCoord_cellLeft]
  rw [hXB, hVB]; simp only [nodalRes1D_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem mul_nodalRes1D_upwind (a : ℝ) (u : Fin (k + 1) → ℝ)
    (l1 r1 l2 r2 : ℝ) (ig : Fin (k + 1)) :
    a * nodalRes1D k u (if 0 ≤ a then l1 else r1) (if 0 ≤ a then l2 else r2) ig =
      max a 0 * nodalRes1D k u l1 l2 ig + min a 0 * nodalRes1D k u r1 r2 ig := by
  by_cases ha : 0 ≤ a
  · simp [ha]
  · have ha' := (lt_of_not_ge ha).le; simp [ha, max_eq_right ha', min_eq_left ha']

/-- Equivalence connecting nodal quadrature form to repaired upwind nodal DG. -/
theorem nodalDG0_iff_repairedDG1 (dfdt fL fC fR fB fT : Fin (k + 1) → Fin (k + 1) → ℝ)
    (E_x : Fin (k + 1) → ℝ) (ig jg : Fin (k + 1)) :
    (cellWidth PM.xMesh i * cellWidth PM.vMesh j * refGLWeights k ig * refGLWeights k jg *
        dfdt ig jg =
      cellWidth PM.vMesh j * refGLWeights k jg * physNode PM.vMesh k j jg *
        nodalRes1D k (fun ig' ↦ fC ig' jg)
          (if 0 ≤ physNode PM.vMesh k j jg then cellTraceRight k (fun ig' ↦ fL ig' jg)
            else cellTraceLeft k (fun ig' ↦ fC ig' jg))
          (if 0 ≤ physNode PM.vMesh k j jg then cellTraceRight k (fun ig' ↦ fC ig' jg)
            else cellTraceLeft k (fun ig' ↦ fR ig' jg)) ig +
      cellWidth PM.xMesh i * refGLWeights k ig * E_x ig * nodalRes1D k (fC ig)
        (if 0 ≤ E_x ig then cellTraceRight k (fB ig) else cellTraceLeft k (fC ig))
        (if 0 ≤ E_x ig then cellTraceRight k (fC ig) else cellTraceLeft k (fT ig)) jg) ↔
      dfdt ig jg = repairedDG1RHS PM i j fL fC fR fB fT E_x ig jg := by
  have hx := cellWidth_ne_zero PM.xMesh i; have hv := cellWidth_ne_zero PM.vMesh j
  have wi := (refGLWeights_pos k ig).ne'; have wj := (refGLWeights_pos k jg).ne'
  refine ⟨fun h ↦ mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hx hv) wi) wj)
      (h.trans ?_), fun h ↦ (congrArg _ h).trans ?_⟩
  all_goals
    simp only [repairedDG1RHS_apply, upwindNegDivPos_apply, upwindNegDivNeg_apply]
    field_simp [hx, hv, wi, wj]; simp only [mul_assoc, mul_nodalRes1D_upwind]; ring
end CellEquiv

section Erratum
variable (k : ℕ) (h vPos : ℝ) (uL uC : Fin (k + 1) → ℝ) (ig : Fin (k + 1))
/-- Literal `v^+` upwind RHS term with the `-` boundary sign in `\eqref{eq:DG_1}`
(`algorithm.tex:118`). -/
@[expose] noncomputable def erratum_literalDG1RhsPos : ℝ := (vPos / (refGLWeights k ig * h)) *
  (∑ ig'' : Fin (k + 1), refGLWeights k ig'' *
      (lagrange1D k ig).derivative.eval (refGLNodes k ig'') * uC ig'' -
    cellTraceRight k uC * (lagrange1D k ig).eval (1 / 2) -
    cellTraceRight k uL * (lagrange1D k ig).eval (-1 / 2))
theorem erratum_literalDG1RhsPos_def : erratum_literalDG1RhsPos k h vPos uL uC =
    fun ig ↦ erratum_literalDG1RhsPos k h vPos uL uC ig := rfl
@[simp, grind =] theorem erratum_literalDG1RhsPos_apply :
    erratum_literalDG1RhsPos k h vPos uL uC ig = (vPos / (refGLWeights k ig * h)) *
      (∑ ig'' : Fin (k + 1), refGLWeights k ig'' *
          (lagrange1D k ig).derivative.eval (refGLNodes k ig'') * uC ig'' -
        cellTraceRight k uC * (lagrange1D k ig).eval (1 / 2) -
        cellTraceRight k uL * (lagrange1D k ig).eval (-1 / 2)) := rfl
end Erratum

/-- For `k = 0`, `h = 1`, symmetric velocity domain `[-2, 2]` (`[-2, 0, 2]`), cell `(i, j) = (1, 1)`
with `v = 1 > 0`, `E = 0`, and constant `f ≡ 1`, the literal `-` boundary sign in
`\eqref{eq:DG_1}` (`algorithm.tex:118`) evaluates to `-2 ≠ 0`, whereas the repaired `+` form gives
`0`. -/
theorem erratum_eq_DG1_sign_counterexample :
    let xM : GridPartition1D := ⟨2, by omega, ![0, 1, 2], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num⟩
    let vM : GridPartition1D := ⟨2, by omega, ![-2, 0, 2], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num⟩
    let PM : PhaseMesh1D1V 0 := ⟨xM, vM⟩
    PM.vMesh.iface 0 = -2 ∧ PM.vMesh.iface (Fin.last 2) = 2 ∧
      PM.xMesh.cellWidth 1 = 1 ∧ PM.vMesh.physNode 0 1 0 = 1 ∧
      erratum_literalDG1RhsPos 0 1 (max (PM.vMesh.physNode 0 1 0) 0)
        (fun _ ↦ 1) (fun _ ↦ 1) 0 = -2 ∧
      erratum_literalDG1RhsPos 0 1 (max (PM.vMesh.physNode 0 1 0) 0)
        (fun _ ↦ 1) (fun _ ↦ 1) 0 ≠ 0 ∧
      repairedDG1RHS PM 1 1 (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 0) 0 0 = 0 := by
  intro xM vM PM
  have hvNode : PM.vMesh.physNode 0 1 0 = 1 := by
    simp only [PM, vM, GridPartition1D.physNode_apply, GridPartition1D.cellCenter_apply,
      GridPartition1D.cellWidth_apply, refGLNodes_apply,
      Quadrature.gaussLegendreUnitNodes_zero_zero]; norm_num
  have hw0 : refGLWeights 0 0 = 1 := by
    rw [refGLWeights_apply, Quadrature.gaussLegendreUnitRule_zero_weights_zero]
  have hlag : lagrange1D 0 0 = 1 := by rw [lagrange1D_def, Lagrange.basis]; simp
  have herr : erratum_literalDG1RhsPos 0 1 (max (PM.vMesh.physNode 0 1 0) 0)
      (fun _ ↦ 1) (fun _ ↦ 1) 0 = -2 := by
    rw [hvNode, erratum_literalDG1RhsPos_apply, hw0, cellTraceRight_const, hlag]; norm_num
  refine ⟨by simp [PM, vM], by simp [PM, vM], by simp [PM, xM]; norm_num, hvNode, herr,
    by rw [herr]; norm_num, ?_⟩
  simp only [repairedDG1RHS_apply, upwindNegDivPos_const, upwindNegDivNeg_const]; ring

end Papers.arxiv_2210_07208
