/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryuji Takagi, Hiroyasu Tajima, Mile Gu,
   "Universal Sampling Lower Bounds for Quantum Error Mitigation", arXiv:2208.09178,
   https://arxiv.org/abs/2208.09178, DOI: https://doi.org/10.1103/PhysRevLett.131.210602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09178.BallCarlenLieb
public import Papers.arxiv_2208_09178.KatsubeAndContinuity
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Lagrange

/-!
# `M`-Qubit Quantum Log-Sobolev Inequality (`LSI-2`)

This module proves the `M`-qubit quantum log-Sobolev inequality `LSI-2` (`quantum_lsi2`) by
induction on the number of qubits `M`, combining `ballCarlenLieb_q2` with a block decomposition
separating qubit `0` from the remaining `M` qubits, the 1-qubit scalar log-Sobolev inequality,
and the polar-decomposition Dirichlet-form contraction `ℰ_m(|B|) + ℰ_m(|Bᴴ|) ≤ 2 ℰ_m(B)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09178

open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate
open Matrix Cslib.Quantum Filter Topology


theorem cfc_diagonal_real' {α : Type*} [Fintype α] [DecidableEq α]
    (f : ℝ → ℝ) (d : α → ℝ) :
    cfc f (diagonal fun i => (d i : ℂ)) = diagonal fun i => (f (d i) : ℂ) := by
  classical
  let D : Matrix α α ℂ := diagonal fun i => (d i : ℂ)
  have hD : D.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  let T : Set ℝ := spectrum ℝ D ∪ Set.range d
  have hT : T.Finite := D.finite_real_spectrum.union (Set.finite_range d)
  let P := Lagrange.interpolate hT.toFinset id f
  have hp (r : ℝ) (hr : r ∈ T) : P.eval r = f r :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hT.mem_toFinset.mpr hr)
  have hc : cfc f D = Polynomial.aeval D P := by
    rw [← cfc_polynomial P D hD.isSelfAdjoint]
    exact cfc_congr fun r hr => (hp r (Or.inl hr)).symm
  have haeval (Q : Polynomial ℝ) :
      Polynomial.aeval D Q = diagonal fun i => ((Q.eval (d i) : ℝ) : ℂ) := by
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, ihp, ihq]
      ext i j; by_cases hij : i = j <;> simp [hij, Polynomial.eval_add]
    | monomial n r =>
      rw [Polynomial.aeval_monomial]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [D, Algebra.algebraMap_eq_smul_one, diagonal_pow, Polynomial.eval_monomial,
          Complex.real_smul]
      · simp [D, Algebra.algebraMap_eq_smul_one, diagonal_pow, hij]
  rw [hc, haeval P]
  congr 1; funext i
  exact congrArg Complex.ofReal (hp (d i) (Or.inr ⟨i, rfl⟩))

/-! ### Block Decomposition on `Fin (M + 1) → Bool` -/

private def eSplit (M : ℕ) : Bool × (Fin M → Bool) ≃ (Fin (M + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by ext <;> simp
  right_inv f := by funext i; cases i using Fin.cases <;> rfl

private def ofBlocks {M : ℕ}
    (A B C D : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    Matrix (Fin (M + 1) → Bool) (Fin (M + 1) → Bool) ℂ :=
  Matrix.of fun x y =>
    match x 0, y 0 with
    | false, false => A (Fin.tail x) (Fin.tail y)
    | false, true => B (Fin.tail x) (Fin.tail y)
    | true, false => C (Fin.tail x) (Fin.tail y)
    | true, true => D (Fin.tail x) (Fin.tail y)

private def blockUL {M : ℕ} (X : Matrix (Fin (M + 1) → Bool) (Fin (M + 1) → Bool) ℂ) :
    Matrix (Fin M → Bool) (Fin M → Bool) ℂ :=
  Matrix.of fun x y => X (Fin.cons false x) (Fin.cons false y)

private def blockUR {M : ℕ} (X : Matrix (Fin (M + 1) → Bool) (Fin (M + 1) → Bool) ℂ) :
    Matrix (Fin M → Bool) (Fin M → Bool) ℂ :=
  Matrix.of fun x y => X (Fin.cons false x) (Fin.cons true y)

private def blockLL {M : ℕ} (X : Matrix (Fin (M + 1) → Bool) (Fin (M + 1) → Bool) ℂ) :
    Matrix (Fin M → Bool) (Fin M → Bool) ℂ :=
  Matrix.of fun x y => X (Fin.cons true x) (Fin.cons false y)

private def blockLR {M : ℕ} (X : Matrix (Fin (M + 1) → Bool) (Fin (M + 1) → Bool) ℂ) :
    Matrix (Fin M → Bool) (Fin M → Bool) ℂ :=
  Matrix.of fun x y => X (Fin.cons true x) (Fin.cons true y)

private theorem ofBlocks_blocks {M : ℕ}
    (X : Matrix (Fin (M + 1) → Bool) (Fin (M + 1) → Bool) ℂ) :
    ofBlocks (blockUL X) (blockUR X) (blockLL X) (blockLR X) = X := by
  ext x y
  have hx : Fin.cons (x 0) (Fin.tail x) = x := by
    funext i; cases i using Fin.cases <;> rfl
  have hy : Fin.cons (y 0) (Fin.tail y) = y := by
    funext i; cases i using Fin.cases <;> rfl
  cases hx0 : x 0 <;> cases hy0 : y 0 <;>
  · simp only [ofBlocks, blockUL, blockUR, blockLL, blockLR, hx0, hy0, Matrix.of_apply]
    congr 1
    · rw [← hx0, hx]
    · rw [← hy0, hy]

private theorem ofBlocks_add {M : ℕ}
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    ofBlocks A₁ B₁ C₁ D₁ + ofBlocks A₂ B₂ C₂ D₂ =
      ofBlocks (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext x y; cases hx : x 0 <;> cases hy : y 0 <;> simp [ofBlocks, hx, hy]

private theorem ofBlocks_sub {M : ℕ}
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    ofBlocks A₁ B₁ C₁ D₁ - ofBlocks A₂ B₂ C₂ D₂ =
      ofBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext x y; cases hx : x 0 <;> cases hy : y 0 <;> simp [ofBlocks, hx, hy]

private theorem ofBlocks_neg {M : ℕ}
    (A B C D : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    -ofBlocks A B C D = ofBlocks (-A) (-B) (-C) (-D) := by
  ext x y; cases hx : x 0 <;> cases hy : y 0 <;> simp [ofBlocks, hx, hy]

private theorem ofBlocks_smul {M : ℕ} (c : ℂ)
    (A B C D : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    c • ofBlocks A B C D = ofBlocks (c • A) (c • B) (c • C) (c • D) := by
  ext x y; cases hx : x 0 <;> cases hy : y 0 <;> simp [ofBlocks, hx, hy]

private theorem ofBlocks_one {M : ℕ} :
    ofBlocks (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) 0 0 1 = 1 := by
  ext x y
  have heq : x = y ↔ x 0 = y 0 ∧ Fin.tail x = Fin.tail y := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, ht⟩
      funext i; cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact congrFun ht j
  cases hx : x 0 <;> cases hy : y 0 <;> simp [ofBlocks, hx, hy, Matrix.one_apply, heq]

private theorem ofBlocks_conjTranspose {M : ℕ}
    (A B C D : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    (ofBlocks A B C D)ᴴ = ofBlocks Aᴴ Cᴴ Bᴴ Dᴴ := by
  ext x y
  cases hx : x 0 <;> cases hy : y 0 <;> simp [ofBlocks, hx, hy, Matrix.conjTranspose_apply]

private theorem ofBlocks_mul {M : ℕ}
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    ofBlocks A₁ B₁ C₁ D₁ * ofBlocks A₂ B₂ C₂ D₂ =
      ofBlocks (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext x y
  simp only [Matrix.mul_apply]
  rw [← (eSplit M).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  cases hx : x 0 <;> cases hy : y 0 <;>
    simp [ofBlocks, eSplit, hx, hy, Matrix.mul_apply, add_comm]

private theorem ofBlocks_trace {M : ℕ}
    (A B C D : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    (ofBlocks A B C D).trace = A.trace + D.trace := by
  simp only [Matrix.trace, Matrix.diag]
  rw [← (eSplit M).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [ofBlocks, eSplit, add_comm]

private theorem blockUL_posSemidef {M : ℕ}
    {X : Matrix (Fin (M + 1) → Bool) (Fin (M + 1) → Bool) ℂ} (hX : X.PosSemidef) :
    (blockUL X).PosSemidef := by
  have hH : (blockUL X).IsHermitian := by
    ext x y
    have := congrFun (congrFun hX.isHermitian.eq (Fin.cons false x)) (Fin.cons false y)
    simpa [blockUL, Matrix.conjTranspose_apply] using this
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun v => ?_⟩
  let w : (Fin (M + 1) → Bool) → ℂ := fun z => if z 0 = false then v (Fin.tail z) else 0
  have hnn := hX.dotProduct_mulVec_nonneg w
  have heq : star w ⬝ᵥ (X *ᵥ w) = star v ⬝ᵥ (blockUL X *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [← (eSplit M).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [eSplit, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons, w, ↓reduceIte,
      Bool.true_eq_false, star_zero, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [← (eSplit M).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [eSplit, blockUL]
  rwa [← heq]

private theorem blockLR_posSemidef {M : ℕ}
    {X : Matrix (Fin (M + 1) → Bool) (Fin (M + 1) → Bool) ℂ} (hX : X.PosSemidef) :
    (blockLR X).PosSemidef := by
  have hH : (blockLR X).IsHermitian := by
    ext x y
    have := congrFun (congrFun hX.isHermitian.eq (Fin.cons true x)) (Fin.cons true y)
    simpa [blockLR, Matrix.conjTranspose_apply] using this
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun v => ?_⟩
  let w : (Fin (M + 1) → Bool) → ℂ := fun z => if z 0 = true then v (Fin.tail z) else 0
  have hnn := hX.dotProduct_mulVec_nonneg w
  have heq : star w ⬝ᵥ (X *ᵥ w) = star v ⬝ᵥ (blockLR X *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [← (eSplit M).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [eSplit, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons, w, ↓reduceIte,
      Bool.false_eq_true, star_zero, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [← (eSplit M).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [eSplit, blockLR]
  rwa [← heq]

private theorem vonNeumannEntropy_ofBlocks_diag {M : ℕ}
    {A D : Matrix (Fin M → Bool) (Fin M → Bool) ℂ} (hA : A.IsHermitian) (hD : D.IsHermitian) :
    (ofBlocks A 0 0 D).vonNeumannEntropy = A.vonNeumannEntropy + D.vonNeumannEntropy := by
  let Ua : Matrix (Fin M → Bool) (Fin M → Bool) ℂ := (hA.eigenvectorUnitary : Matrix _ _ ℂ)
  let Ud : Matrix (Fin M → Bool) (Fin M → Bool) ℂ := (hD.eigenvectorUnitary : Matrix _ _ ℂ)
  have hUa1 : Ua * Uaᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hUd1 : Ud * Udᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD.eigenvectorUnitary.2
  let U := ofBlocks Ua 0 0 Ud
  have hU_mem : U ∈ unitaryGroup (Fin (M + 1) → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp only [U, ofBlocks_conjTranspose, conjTranspose_zero, ofBlocks_mul, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, hUa1, hUd1, ofBlocks_one]
  let d : (Fin (M + 1) → Bool) → ℝ := fun x =>
    if x 0 = false then hA.eigenvalues (Fin.tail x) else hD.eigenvalues (Fin.tail x)
  have hdiag_blocks : diagonal (fun x => (d x : ℂ)) =
      ofBlocks (diagonal fun x => (hA.eigenvalues x : ℂ)) 0 0
        (diagonal fun x => (hD.eigenvalues x : ℂ)) := by
    ext x y
    have heq : x = y ↔ x 0 = y 0 ∧ Fin.tail x = Fin.tail y := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩; funext i; cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact congrFun ht j
    cases hx : x 0 <;> cases hy : y 0 <;>
      simp [ofBlocks, d, hx, hy, Matrix.diagonal_apply, heq]
  have hspecA : A = Ua * diagonal (fun x => (hA.eigenvalues x : ℂ)) * Uaᴴ := by
    simpa [Ua, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hspecD : D = Ud * diagonal (fun x => (hD.eigenvalues x : ℂ)) * Udᴴ := by
    simpa [Ud, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hD.spectral_theorem
  have hconj : ofBlocks A 0 0 D = U * diagonal (fun x => (d x : ℂ)) * Uᴴ := by
    rw [hdiag_blocks]
    dsimp only [U]
    rw [ofBlocks_conjTranspose, conjTranspose_zero, ofBlocks_mul, ofBlocks_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← hspecA, ← hspecD]
  have hD_herm : (diagonal fun x => (d x : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext x; simp)
  rw [hconj, vonNeumannEntropy_conj_unitary hD_herm hU_mem, Matrix.vonNeumannEntropy_def,
    cfc_diagonal_real', trace_diagonal, RCLike.re_to_complex, Complex.re_sum]
  have hre : ∑ x, ((Real.negMulLog (d x) : ℝ) : ℂ).re = ∑ x, Real.negMulLog (d x) :=
    Finset.sum_congr rfl fun x _ => Complex.ofReal_re _
  rw [hre, ← (eSplit M).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [eSplit, Equiv.coe_fn_mk, d, Fin.cons_zero, Fin.tail_cons, ↓reduceIte,
    Bool.true_eq_false]
  rw [hA.vonNeumannEntropy_eq_sum_negMulLog, hD.vonNeumannEntropy_eq_sum_negMulLog, add_comm]

/-! ### Single-Qubit Pauli Action on Blocks and Dirichlet Form -/

/-- The `L^2` Dirichlet form of the single-qubit completely depolarizing channel on qubit `m`:
`ℰ_m(X) = Tr(Xᴴ X).re - Tr(Xᴴ Φ_m(X)).re`. -/
@[expose] def dirichletForm (M : ℕ) (m : Fin M)
    (X : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) : ℝ :=
  (Xᴴ * X).trace.re - (Xᴴ * (singleQubitCompleteDepolarizing M m).apply X).trace.re

theorem dirichletForm_eq_sub (M : ℕ) (m : Fin M)
    (X : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    dirichletForm M m X =
      (Xᴴ * X).trace.re - (Xᴴ * (singleQubitCompleteDepolarizing M m).apply X).trace.re := rfl

theorem apply_singleQubitCompleteDepolarizing_eq_sum' (M : ℕ) (m : Fin M)
    (ρ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    (singleQubitCompleteDepolarizing M m).apply ρ =
      ((4 : ℂ)⁻¹) • ∑ a : Bool, ∑ b : Bool,
        pauliString (Pi.single m a) (Pi.single m b) * ρ *
          (pauliString (Pi.single m a) (Pi.single m b))ᴴ :=
  apply_singleQubitCompleteDepolarizing_eq_sum M m ρ

private theorem pauliString_zero_blocks (M : ℕ) :
    pauliString (Pi.single (0 : Fin (M + 1)) false) (Pi.single 0 false) = ofBlocks 1 0 0 1 ∧
    pauliString (Pi.single (0 : Fin (M + 1)) true) (Pi.single 0 false) = ofBlocks 0 1 1 0 ∧
    pauliString (Pi.single (0 : Fin (M + 1)) false) (Pi.single 0 true) = ofBlocks 1 0 0 (-1) ∧
    pauliString (Pi.single (0 : Fin (M + 1)) true) (Pi.single 0 true) = ofBlocks 0 (-1) 1 0 := by
  have hdot : ∀ (b : Bool) (z : Fin (M + 1) → Bool),
      (Pi.single (0 : Fin (M + 1)) b : Fin (M + 1) → Bool) ⬝ᵥ z = (b && z 0) := fun b z => by
    unfold dotProduct
    rw [Finset.sum_eq_single (0 : Fin (M + 1))]
    · simp only [Pi.single_eq_same]; cases b <;> cases z 0 <;> rfl
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have htail_eq : ∀ (a : Bool) (x y : Fin (M + 1) → Bool),
      y = x + Pi.single (0 : Fin (M + 1)) a ↔
        y 0 = (x 0 != a) ∧ Fin.tail y = Fin.tail x := fun a x y => by
    constructor
    · intro h; subst h
      refine ⟨?_, ?_⟩
      · simp only [Pi.add_apply, Pi.single_eq_same]; cases x 0 <;> cases a <;> rfl
      · funext j; simp [Fin.tail]
    · rintro ⟨h0, ht⟩
      funext i; cases i using Fin.cases with
      | zero =>
        simp only [Pi.add_apply, Pi.single_eq_same, h0]; cases x 0 <;> cases a <;> rfl
      | succ j =>
        have := congrFun ht j
        simpa [Fin.tail] using this
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext x y
    simp only [pauliString_apply, hdot, htail_eq]
    cases hx : x 0 <;> cases hy : y 0 <;> by_cases h : Fin.tail x = Fin.tail y <;>
      simp [ofBlocks, Matrix.one_apply, Cslib.BitString.signVal, hx, hy, eq_comm, h]

private theorem pauliString_succ_blocks (M : ℕ) (m : Fin M) (a b : Bool) :
    pauliString (Pi.single m.succ a) (Pi.single m.succ b) =
      ofBlocks (pauliString (Pi.single m a) (Pi.single m b)) 0 0
        (pauliString (Pi.single m a) (Pi.single m b)) := by
  have hdot : ∀ z : Fin (M + 1) → Bool,
      (Pi.single m.succ b : Fin (M + 1) → Bool) ⬝ᵥ z =
        (Pi.single m b : Fin M → Bool) ⬝ᵥ Fin.tail z := fun z => by
    unfold dotProduct
    rw [Finset.sum_eq_single m.succ, Finset.sum_eq_single m]
    · simp [Fin.tail]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ m) h
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ m.succ) h
  have hadd : ∀ x y : Fin (M + 1) → Bool,
      y = x + Pi.single m.succ a ↔
        y 0 = x 0 ∧ Fin.tail y = Fin.tail x + Pi.single m a := fun x y => by
    constructor
    · intro h; subst h
      refine ⟨by simp, ?_⟩
      funext j
      by_cases hjm : j = m
      · subst hjm; simp [Fin.tail]
      · have hne : j.succ ≠ m.succ := fun h => hjm (Fin.succ_injective _ h)
        simp [Fin.tail, Pi.single_eq_of_ne hjm, Pi.single_eq_of_ne hne]
    · rintro ⟨h0, ht⟩
      funext i; cases i using Fin.cases with
      | zero => simp [h0]
      | succ j =>
        have := congrFun ht j
        by_cases hjm : j = m
        · subst hjm; simpa [Fin.tail] using this
        · have hne : j.succ ≠ m.succ := fun h => hjm (Fin.succ_injective _ h)
          simpa [Fin.tail, Pi.single_eq_of_ne hjm, Pi.single_eq_of_ne hne] using this
  ext x y
  simp only [pauliString_apply, hdot, hadd]
  cases hx : x 0 <;> cases hy : y 0 <;> simp [ofBlocks, pauliString_apply, hx, hy]

private theorem apply_depol0_ofBlocks {M : ℕ}
    (A B C D : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    (singleQubitCompleteDepolarizing (M + 1) 0).apply (ofBlocks A B C D) =
      ofBlocks (((2 : ℂ)⁻¹) • (A + D)) 0 0 (((2 : ℂ)⁻¹) • (A + D)) := by
  rw [apply_singleQubitCompleteDepolarizing_eq_sum', Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  obtain ⟨hI, hX, hZ, hXZ⟩ := pauliString_zero_blocks M
  rw [hI, hX, hZ, hXZ]
  simp only [ofBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero, conjTranspose_neg,
    ofBlocks_mul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_zero, zero_add, ofBlocks_add, ofBlocks_smul]
  congr 1
  · ext i j; simp; ring
  · ext i j; simp
  · ext i j; simp
  · ext i j; simp; ring

private theorem apply_depolSucc_ofBlocks {M : ℕ} (m : Fin M)
    (A B C D : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    (singleQubitCompleteDepolarizing (M + 1) m.succ).apply (ofBlocks A B C D) =
      ofBlocks ((singleQubitCompleteDepolarizing M m).apply A)
        ((singleQubitCompleteDepolarizing M m).apply B)
        ((singleQubitCompleteDepolarizing M m).apply C)
        ((singleQubitCompleteDepolarizing M m).apply D) := by
  rw [apply_singleQubitCompleteDepolarizing_eq_sum', apply_singleQubitCompleteDepolarizing_eq_sum',
    apply_singleQubitCompleteDepolarizing_eq_sum', apply_singleQubitCompleteDepolarizing_eq_sum',
    apply_singleQubitCompleteDepolarizing_eq_sum']
  simp_rw [pauliString_succ_blocks, ofBlocks_conjTranspose, conjTranspose_zero, ofBlocks_mul,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  simp only [Fintype.sum_bool, ofBlocks_add, ofBlocks_smul]

/-! ### 1-Qubit Scalar Inequality and Polar-Decomposition Dirichlet-Form Bound -/

/-- 1-qubit scalar log-Sobolev inequality: for all `a, c ≥ 0`,
`(a + c) ln 2 + a ln a + c ln c - (a + c) ln (a + c) ≤ (√a - √c)^2`. -/
private theorem one_qubit_lsi_scalar {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (a + c) * Real.log 2 + a * Real.log a + c * Real.log c - (a + c) * Real.log (a + c) ≤
      (Real.sqrt a - Real.sqrt c) ^ 2 := by
  by_cases hac : a + c = 0
  · have ha0 : a = 0 := by linarith
    have hc0 : c = 0 := by linarith
    subst ha0 hc0; simp
  have hac_pos : 0 < a + c := lt_of_le_of_ne (by linarith) (Ne.symm hac)
  -- Reduce to `u(x) = (1 - √(1 - x^2)) - (1/2)((1+x) ln(1+x) + (1-x) ln(1-x)) ≥ 0` on `[-1, 1]`
  have hunit : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (1 / 2) * ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) ≤
        1 - Real.sqrt (1 - x ^ 2) := by
    intro x hx0 hx1
    by_cases hx_eq : x = 1
    · subst hx_eq
      have h1 : (1 / 2 : ℝ) * ((1 + 1) * Real.log (1 + 1) + (1 - 1) * Real.log (1 - 1)) =
          Real.log 2 := by norm_num; ring
      rw [h1]; norm_num; linarith [log_two_lt_one]
    have hx_lt : x < 1 := lt_of_le_of_ne hx1 hx_eq
    let u : ℝ → ℝ := fun s =>
      (1 - Real.sqrt (1 - s ^ 2)) -
        (1 / 2) * ((1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s))
    let u' : ℝ → ℝ := fun s =>
      s / Real.sqrt (1 - s ^ 2) - (1 / 2) * (Real.log (1 + s) - Real.log (1 - s))
    have hu_deriv : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivAt u (u' s) s := by
      intro s hs
      have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have h1ps : 0 < 1 + s := by linarith [hs.1]
      have h1ms : 0 < 1 - s := by linarith [hs.2]
      have hd_in : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-2 * s) s := by
        have hp := hasDerivAt_pow 2 s
        have h := (hasDerivAt_const s (1 : ℝ)).fun_sub hp
        have heq : (0 : ℝ) - (2 : ℕ) * s ^ (2 - 1) = -2 * s := by push_cast; ring
        rwa [heq] at h
      have hd_sq : HasDerivAt (fun r : ℝ => 1 - Real.sqrt (1 - r ^ 2))
          (s / Real.sqrt (1 - s ^ 2)) s := by
        have h := (hasDerivAt_const s (1 : ℝ)).fun_sub (hd_in.sqrt (ne_of_gt h1ms2))
        have heq : 0 - (-2 * s) / (2 * Real.sqrt (1 - s ^ 2)) = s / Real.sqrt (1 - s ^ 2) := by
          field_simp [ne_of_gt (Real.sqrt_pos.mpr h1ms2)]; ring
        rwa [heq] at h
      have hd_p :
          HasDerivAt (fun r : ℝ => (1 + r) * Real.log (1 + r)) (Real.log (1 + s) + 1) s := by
        have hlin : HasDerivAt (fun r : ℝ => 1 + r) 1 s := by
          simpa using (hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id s)
        have h := hlin.fun_mul (hlin.log (ne_of_gt h1ps))
        have heq : 1 * Real.log (1 + s) + (1 + s) * (1 / (1 + s)) = Real.log (1 + s) + 1 := by
          rw [one_mul, mul_div_cancel₀ _ (ne_of_gt h1ps)]
        rwa [heq] at h
      have hd_m : HasDerivAt (fun r : ℝ => (1 - r) * Real.log (1 - r))
          (-(Real.log (1 - s) + 1)) s := by
        have hlin : HasDerivAt (fun r : ℝ => 1 - r) (-1) s := by
          simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
        have h := hlin.fun_mul (hlin.log (ne_of_gt h1ms))
        have heq : -1 * Real.log (1 - s) + (1 - s) * (-1 / (1 - s)) = -(Real.log (1 - s) + 1) := by
          field_simp [ne_of_gt h1ms]; ring
        rwa [heq] at h
      have htot := hd_sq.fun_sub ((hd_p.fun_add hd_m).const_mul (1 / 2))
      have heq : s / Real.sqrt (1 - s ^ 2) -
          1 / 2 * (Real.log (1 + s) + 1 + -(Real.log (1 - s) + 1)) = u' s := by
        dsimp only [u']; ring
      rwa [heq] at htot
    have hu'_deriv : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt u' ((1 - Real.sqrt (1 - s ^ 2)) / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))) s := by
      intro s hs
      have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hsq_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h1ms2
      have h1ps : 0 < 1 + s := by linarith [hs.1]
      have h1ms : 0 < 1 - s := by linarith [hs.2]
      have hd_in : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-2 * s) s := by
        have h := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)
        have heq : (0 : ℝ) - (2 : ℕ) * s ^ (2 - 1) = -2 * s := by push_cast; ring
        rwa [heq] at h
      have hd1 : HasDerivAt (fun r : ℝ => r / Real.sqrt (1 - r ^ 2))
          (1 / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))) s := by
        have h := (hasDerivAt_id s).fun_div (hd_in.sqrt (ne_of_gt h1ms2)) (ne_of_gt hsq_pos)
        dsimp only [id_eq] at h
        have hsq2 : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (le_of_lt h1ms2)
        have heq : (1 * Real.sqrt (1 - s ^ 2) - s * (-2 * s / (2 * Real.sqrt (1 - s ^ 2)))) /
            Real.sqrt (1 - s ^ 2) ^ 2 = 1 / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2)) := by
          rw [hsq2]
          field_simp [ne_of_gt h1ms2, ne_of_gt hsq_pos]
          rw [hsq2]; ring
        rwa [heq] at h
      have hd2 : HasDerivAt (fun r : ℝ => (1 / 2) * (Real.log (1 + r) - Real.log (1 - r)))
          (1 / (1 - s ^ 2)) s := by
        have hp : HasDerivAt (fun r : ℝ => 1 + r) 1 s := by
          simpa using (hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id s)
        have hm : HasDerivAt (fun r : ℝ => 1 - r) (-1) s := by
          simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
        have h := ((hp.log (ne_of_gt h1ps)).fun_sub (hm.log (ne_of_gt h1ms))).const_mul (1 / 2)
        have heq : 1 / 2 * (1 / (1 + s) - -1 / (1 - s)) = 1 / (1 - s ^ 2) := by
          field_simp [ne_of_gt h1ps, ne_of_gt h1ms]; ring
        rwa [heq] at h
      have htot := hd1.fun_sub hd2
      have heq : 1 / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2)) - 1 / (1 - s ^ 2) =
          (1 - Real.sqrt (1 - s ^ 2)) / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2)) := by
        field_simp [ne_of_gt h1ms2, ne_of_gt hsq_pos]
      rwa [heq] at htot
    have hu'_mono : MonotoneOn u' (Set.Ico 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun s hs => (hu'_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hu'_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' : s ∈ Set.Ico (0 : ℝ) 1 := interior_subset hs
          rw [(hu'_deriv s hs').deriv]
          have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith [hs'.1, hs'.2]
          have hsq_le1 : Real.sqrt (1 - s ^ 2) ≤ 1 := by
            rw [Real.sqrt_le_one]; nlinarith [hs'.1]
          exact div_nonneg (by linarith)
            (mul_nonneg (le_of_lt h1ms2) (Real.sqrt_nonneg _)))
    have hu'_nn : ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 ≤ u' s := fun s hs => by
      have h0 : u' 0 = 0 := by simp [u']
      rw [← h0]
      exact hu'_mono ⟨le_rfl, zero_lt_one⟩ hs hs.1
    have hu_mono : MonotoneOn u (Set.Ico 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun s hs => (hu_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hu_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hu_deriv s (interior_subset hs)).deriv]
          exact hu'_nn s (interior_subset hs))
    have hux : 0 ≤ u x := by
      have h0 : u 0 = 0 := by simp [u]
      rw [← h0]
      exact hu_mono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx_lt⟩ hx0
    dsimp only [u] at hux
    linarith
  -- Apply `hunit` to `x = |a - c| / (a + c) ∈ [0, 1]`
  set x : ℝ := |a - c| / (a + c)
  have hx0 : 0 ≤ x := div_nonneg (abs_nonneg _) (le_of_lt hac_pos)
  have hx1 : x ≤ 1 := (div_le_one hac_pos).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hbound := hunit x hx0 hx1
  have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt hac_pos)
  have h1px : (a + c) * ((1 + x) / 2) = max a c := by
    rcases le_total c a with hca | hac'
    · rw [max_eq_left hca]; dsimp only [x]; rw [abs_of_nonneg (by linarith)]
      field_simp [ne_of_gt hac_pos]; ring
    · rw [max_eq_right hac']; dsimp only [x]; rw [abs_of_nonpos (by linarith)]
      field_simp [ne_of_gt hac_pos]; ring
  have h1mx : (a + c) * ((1 - x) / 2) = min a c := by
    rcases le_total c a with hca | hac'
    · rw [min_eq_right hca]; dsimp only [x]; rw [abs_of_nonneg (by linarith)]
      field_simp [ne_of_gt hac_pos]; ring
    · rw [min_eq_left hac']; dsimp only [x]; rw [abs_of_nonpos (by linarith)]
      field_simp [ne_of_gt hac_pos]; ring
  have hrhs_eq : (a + c) * (1 - Real.sqrt (1 - x ^ 2)) = (Real.sqrt a - Real.sqrt c) ^ 2 := by
    have h1ms2 : 1 - x ^ 2 = (2 * Real.sqrt (a * c) / (a + c)) ^ 2 := by
      dsimp only [x]
      rw [div_pow, div_pow, mul_pow, sq_abs, Real.sq_sqrt (mul_nonneg ha hc)]
      field_simp [ne_of_gt hac_pos]; ring
    rw [h1ms2, Real.sqrt_sq (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (le_of_lt hac_pos)), Real.sqrt_mul ha]
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have hsqc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
    field_simp [ne_of_gt hac_pos]
    nlinarith [hsqa, hsqc]
  have hlhs_eq : (a + c) * ((1 / 2) * ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x))) =
      (a + c) * Real.log 2 + a * Real.log a + c * Real.log c - (a + c) * Real.log (a + c) := by
    have hterm : ∀ u : ℝ, 0 ≤ u → (a + c) * ((u / (a + c)) * Real.log (2 * u / (a + c))) =
        u * Real.log 2 + u * Real.log u - u * Real.log (a + c) := fun u hu => by
      by_cases hu0 : u = 0
      · subst hu0; simp
      have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      rw [Real.log_div (by positivity) (ne_of_gt hac_pos),
        Real.log_mul (by norm_num) (ne_of_gt hupos)]
      field_simp [ne_of_gt hac_pos]
    have h1 : 1 + x = 2 * max a c / (a + c) := by
      have := h1px; field_simp [ne_of_gt hac_pos] at this ⊢; linarith
    have h2 : 1 - x = 2 * min a c / (a + c) := by
      have := h1mx; field_simp [ne_of_gt hac_pos] at this ⊢; linarith
    have halg : (a + c) * ((1 / 2) * ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x))) =
        (a + c) * ((max a c / (a + c)) * Real.log (2 * max a c / (a + c))) +
          (a + c) * ((min a c / (a + c)) * Real.log (2 * min a c / (a + c))) := by
      rw [h1, h2]; ring
    rw [halg, hterm (max a c) (le_max_of_le_left ha), hterm (min a c) (le_min ha hc)]
    rcases le_total c a with hca | hac'
    · rw [max_eq_left hca, min_eq_right hca]; ring
    · rw [max_eq_right hac', min_eq_left hac']; ring
  linarith

/-- Polar-decomposition Dirichlet-form contraction: for any matrix `B` on `M` qubits,
`ℰ_m(|B|) + ℰ_m(|Bᴴ|) ≤ 2 ℰ_m(B)` and `phiEnt |Bᴴ| = phiEnt |B|`. -/
private theorem dirichletForm_polar_le (M : ℕ) (m : Fin M)
    (B : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    let Br := CFC.sqrt (Bᴴ * B)
    let Bl := CFC.sqrt (B * Bᴴ)
    dirichletForm M m Br + dirichletForm M m Bl ≤ 2 * dirichletForm M m B ∧
      phiEnt Bl = phiEnt Br := by
  intro Br Bl
  obtain ⟨U, hU, hpolar⟩ := Matrix.exists_unitary_polar B
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU'' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hBr_psd : Br.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hBr_H : Brᴴ = Br := hBr_psd.isHermitian.eq
  have hBl_psd : Bl.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hBl_H : Blᴴ = Bl := hBl_psd.isHermitian.eq
  have hBr_sq : Br * Br = Bᴴ * B :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self B).nonneg
  have hBl_sq : Bl * Bl = B * Bᴴ :=
    CFC.sqrt_mul_sqrt_self _
      (by simpa using Matrix.posSemidef_conjTranspose_mul_self Bᴴ : (B * Bᴴ).PosSemidef).nonneg
  have hBl_eq : Bl = U * Br * Uᴴ := by
    have hconj_psd : (U * Br * Uᴴ).PosSemidef := hBr_psd.mul_mul_conjTranspose_same U
    have hsq : (U * Br * Uᴴ) * (U * Br * Uᴴ) = B * Bᴴ := by
      calc
        (U * Br * Uᴴ) * (U * Br * Uᴴ) = U * Br * (Uᴴ * U) * Br * Uᴴ := by
          simp only [Matrix.mul_assoc]
        _ = U * (Br * Br) * Uᴴ := by rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * (Bᴴ * B) * Uᴴ := by rw [hBr_sq]
        _ = (U * Br) * (U * Br)ᴴ := by
          rw [conjTranspose_mul, hBr_H, ← hBr_sq]; simp only [Matrix.mul_assoc]
        _ = B * Bᴴ := by rw [hpolar]
    have hsqrt_sq := CFC.sqrt_mul_self (U * Br * Uᴴ) hconj_psd.nonneg
    dsimp only [Bl]
    rw [← hsq, hsqrt_sq]
  have hphi_eq : phiEnt Bl = phiEnt Br := by
    rw [hBl_eq, phiEnt_conj_unitary hBr_psd.isHermitian hU]
  refine ⟨?_, hphi_eq⟩
  -- For any matrix `P`, `2 Re Tr(Bᴴ P B Pᴴ) ≤ Re Tr(Br P Br Pᴴ) + Re Tr(Bl P Bl Pᴴ)`
  have hP_bound : ∀ P : Matrix (Fin M → Bool) (Fin M → Bool) ℂ,
      2 * (Bᴴ * (P * B * Pᴴ)).trace.re ≤
        (Brᴴ * (P * Br * Pᴴ)).trace.re + (Blᴴ * (P * Bl * Pᴴ)).trace.re := by
    intro P
    let R := CFC.sqrt Br
    have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hR_H : Rᴴ = R := hR_psd.isHermitian.eq
    have hR2 : R * R = Br := CFC.sqrt_mul_sqrt_self _ hBr_psd.nonneg
    let A₁ := R * P * R
    let A₂ := R * Uᴴ * P * U * R
    have hnn : 0 ≤ ((A₁ - A₂)ᴴ * (A₁ - A₂)).trace.re :=
      (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (A₁ - A₂)).trace_nonneg).1
    have hA1H : A₁ᴴ = R * Pᴴ * R := by
      simp only [A₁, conjTranspose_mul, hR_H, Matrix.mul_assoc]
    have hA2H : A₂ᴴ = R * Uᴴ * Pᴴ * U * R := by
      simp only [A₂, conjTranspose_mul, conjTranspose_conjTranspose, hR_H, Matrix.mul_assoc]
    have ht1 : (A₁ᴴ * A₁).trace = (Brᴴ * (P * Br * Pᴴ)).trace := by
      rw [hA1H, hBr_H]
      calc
        (R * Pᴴ * R * (R * P * R)).trace
          = ((R * Pᴴ * R * R * P) * R).trace := by simp only [Matrix.mul_assoc]
        _ = (R * (R * Pᴴ * R * R * P)).trace := Matrix.trace_mul_comm _ R
        _ = ((R * R) * Pᴴ * (R * R) * P).trace := by simp only [Matrix.mul_assoc]
        _ = ((Br * Pᴴ) * (Br * P)).trace := by rw [hR2]; simp only [Matrix.mul_assoc]
        _ = ((Br * P) * (Br * Pᴴ)).trace := Matrix.trace_mul_comm _ _
        _ = (Br * (P * Br * Pᴴ)).trace := by simp only [Matrix.mul_assoc]
    have ht2 : (A₂ᴴ * A₂).trace = (Blᴴ * (P * Bl * Pᴴ)).trace := by
      rw [hA2H, hBl_H, hBl_eq]
      calc
        (R * Uᴴ * Pᴴ * U * R * (R * Uᴴ * P * U * R)).trace
          = ((R * Uᴴ * Pᴴ * U * R * R * Uᴴ * P * U) * R).trace := by simp only [Matrix.mul_assoc]
        _ = (R * (R * Uᴴ * Pᴴ * U * R * R * Uᴴ * P * U)).trace := Matrix.trace_mul_comm _ R
        _ = ((R * R) * Uᴴ * Pᴴ * U * (R * R) * Uᴴ * P * U).trace := by simp only [Matrix.mul_assoc]
        _ = ((Br * Uᴴ * Pᴴ * (U * Br * Uᴴ) * P) * U).trace := by
            rw [hR2]; simp only [Matrix.mul_assoc]
        _ = (U * (Br * Uᴴ * Pᴴ * (U * Br * Uᴴ) * P)).trace := Matrix.trace_mul_comm _ U
        _ = ((U * Br * Uᴴ * Pᴴ) * (U * Br * Uᴴ * P)).trace := by simp only [Matrix.mul_assoc]
        _ = ((U * Br * Uᴴ * P) * (U * Br * Uᴴ * Pᴴ)).trace := Matrix.trace_mul_comm _ _
        _ = (U * Br * Uᴴ * (P * (U * Br * Uᴴ) * Pᴴ)).trace := by simp only [Matrix.mul_assoc]
    have ht12 : (A₁ᴴ * A₂).trace = (Bᴴ * (P * B * Pᴴ)).trace := by
      have hB_eq : B = U * (R * R) := by rw [hR2, hpolar]
      have hBH_eq : Bᴴ = (R * R) * Uᴴ := by
        rw [hB_eq, conjTranspose_mul, conjTranspose_mul, hR_H, Matrix.mul_assoc]
      rw [hA1H, hBH_eq, hB_eq]
      calc
        (R * Pᴴ * R * (R * Uᴴ * P * U * R)).trace
          = ((R * Pᴴ * R * R * Uᴴ * P * U) * R).trace := by simp only [Matrix.mul_assoc]
        _ = (R * (R * Pᴴ * R * R * Uᴴ * P * U)).trace := Matrix.trace_mul_comm _ R
        _ = (((R * R) * Pᴴ * (R * R) * Uᴴ * P) * U).trace := by simp only [Matrix.mul_assoc]
        _ = (U * ((R * R) * Pᴴ * (R * R) * Uᴴ * P)).trace := Matrix.trace_mul_comm _ U
        _ = ((U * (R * R) * Pᴴ) * ((R * R) * Uᴴ * P)).trace := by simp only [Matrix.mul_assoc]
        _ = (((R * R) * Uᴴ * P) * (U * (R * R) * Pᴴ)).trace := Matrix.trace_mul_comm _ _
        _ = ((R * R) * Uᴴ * (P * (U * (R * R)) * Pᴴ)).trace := by simp only [Matrix.mul_assoc]
    have ht21_re : (A₂ᴴ * A₁).trace.re = (A₁ᴴ * A₂).trace.re := by
      have hconj : (A₁ᴴ * A₂)ᴴ = A₂ᴴ * A₁ := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose]
      rw [← hconj, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
    have hexp : ((A₁ - A₂)ᴴ * (A₁ - A₂)).trace.re =
        (A₁ᴴ * A₁).trace.re + (A₂ᴴ * A₂).trace.re - 2 * (A₁ᴴ * A₂).trace.re := by
      have h1 : (A₁ - A₂)ᴴ * (A₁ - A₂) = A₁ᴴ * A₁ - A₁ᴴ * A₂ - A₂ᴴ * A₁ + A₂ᴴ * A₂ := by
        simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [h1, trace_add, trace_sub, trace_sub, Complex.add_re, Complex.sub_re, Complex.sub_re,
        ht21_re]
      ring
    rw [hexp, ht1, ht2, ht12] at hnn
    linarith
  -- Sum over the 4 single-qubit Paulis on qubit `m`
  have htr_eq : (Brᴴ * Br).trace = (Bᴴ * B).trace ∧ (Blᴴ * Bl).trace = (Bᴴ * B).trace := by
    refine ⟨by rw [hBr_H, hBr_sq], ?_⟩
    rw [hBl_H, hBl_sq, Matrix.trace_mul_comm]
  unfold dirichletForm
  rw [htr_eq.1, htr_eq.2, apply_singleQubitCompleteDepolarizing_eq_sum',
    apply_singleQubitCompleteDepolarizing_eq_sum', apply_singleQubitCompleteDepolarizing_eq_sum']
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_sum, trace_sum]
  have h14_re : ∀ z : ℂ, ((4 : ℂ)⁻¹ * z).re = (1 / 4 : ℝ) * z.re := fun z => by
    have h1 : (4 : ℂ)⁻¹ = ((1 / 4 : ℝ) : ℂ) := by norm_num
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [h14_re, Complex.re_sum]
  have hsum_le :
      2 * ∑ a : Bool, ∑ b : Bool,
          (Bᴴ * (pauliString (Pi.single m a) (Pi.single m b) * B *
            (pauliString (Pi.single m a) (Pi.single m b))ᴴ)).trace.re ≤
      (∑ a : Bool, ∑ b : Bool,
          (Brᴴ * (pauliString (Pi.single m a) (Pi.single m b) * Br *
            (pauliString (Pi.single m a) (Pi.single m b))ᴴ)).trace.re) +
      (∑ a : Bool, ∑ b : Bool,
          (Blᴴ * (pauliString (Pi.single m a) (Pi.single m b) * Bl *
            (pauliString (Pi.single m a) (Pi.single m b))ᴴ)).trace.re) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => hP_bound _
  linarith

/-! ### `M`-Qubit Quantum Log-Sobolev Inequality (`LSI-2`) -/

/-- **Unnormalized `M`-qubit quantum log-Sobolev inequality (`LSI-2`)**:
for every `M : ℕ` and every positive-semidefinite matrix `X` on `M` qubits,
`phiEnt X + M · ln 2 · Tr(X^2) ≤ 2 · ∑_{m : Fin M} ℰ_m(X)`. -/
theorem quantum_lsi2 : ∀ (M : ℕ) (X : Matrix (Fin M → Bool) (Fin M → Bool) ℂ),
    X.PosSemidef →
    phiEnt X + (M : ℝ) * Real.log 2 * (X * X).trace.re ≤
      2 * ∑ m : Fin M, dirichletForm M m X
  | 0, X, hX => by
    simp only [Nat.cast_zero, zero_mul, add_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    -- On `Fin 0 → Bool` (1×1 matrices), `X * X = r • 1` so `phiEnt X = 0`
    let f0 : Fin 0 → Bool := default
    have hX2_psd : (X * X).PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self X
      rwa [hX.isHermitian.eq] at h
    set r : ℝ := ((X * X) f0 f0).re
    have hr_nn : 0 ≤ r := (Complex.nonneg_iff.mp (hX2_psd.diag_nonneg (i := f0))).1
    have hX2_eq : X * X = diagonal (fun _ : Fin 0 → Bool => (r : ℂ)) := by
      ext x y
      have hx : x = f0 := Subsingleton.elim _ _
      have hy : y = f0 := Subsingleton.elim _ _
      subst hx hy
      simp only [Matrix.diagonal_apply_eq]
      exact Complex.ext (Complex.ofReal_re _).symm
        (by rw [Complex.ofReal_im]
            exact (Complex.nonneg_iff.mp (hX2_psd.diag_nonneg (i := f0))).2.symm)
    have htr : (X * X).trace.re = r := by
      rw [hX2_eq, trace_diagonal, Finset.univ_unique, Finset.sum_singleton, Complex.ofReal_re]
    have hvn : (X * X).vonNeumannEntropy = Real.negMulLog r := by
      rw [Matrix.vonNeumannEntropy_def, hX2_eq, cfc_diagonal_real', trace_diagonal,
        Finset.univ_unique, Finset.sum_singleton, RCLike.re_to_complex, Complex.ofReal_re]
    rw [phiEnt_eq_neg_entropy_sub, hvn, htr, Real.negMulLog]
    linarith
  | M + 1, X, hX => by
    let A := blockUL X
    let B := blockUR X
    let C := blockLR X
    have hX_H := hX.isHermitian
    have hLL : blockLL X = Bᴴ := by
      ext x y
      have := congrFun (congrFun hX_H.eq (Fin.cons true x)) (Fin.cons false y)
      simpa [blockLL, blockUR, B, Matrix.conjTranspose_apply] using this.symm
    have hX_blocks : X = ofBlocks A B Bᴴ C := by
      rw [← hLL]; exact (ofBlocks_blocks X).symm
    have hA_psd : A.PosSemidef := blockUL_posSemidef hX
    have hC_psd : C.PosSemidef := blockLR_posSemidef hX
    let Br := CFC.sqrt (Bᴴ * B)
    let Bl := CFC.sqrt (B * Bᴴ)
    have hBr_psd : Br.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hBl_psd : Bl.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hBr2 : Br * Br = Bᴴ * B :=
      CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self B).nonneg
    have hBl2 : Bl * Bl = B * Bᴴ :=
      CFC.sqrt_mul_sqrt_self _
        (by simpa using Matrix.posSemidef_conjTranspose_mul_self Bᴴ : (B * Bᴴ).PosSemidef).nonneg
    -- Decompose `X = P + Q` with `Z0 P Z0ᴴ = P` and `Z0 Q Z0ᴴ = -Q`
    let P := ofBlocks A 0 0 C
    let Q := ofBlocks 0 B Bᴴ 0
    let Z0 := ofBlocks (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) 0 0 (-1)
    have hP_H : P.IsHermitian := by
      unfold Matrix.IsHermitian
      simp [P, ofBlocks_conjTranspose, hA_psd.isHermitian.eq, hC_psd.isHermitian.eq]
    have hQ_H : Q.IsHermitian := by
      unfold Matrix.IsHermitian
      simp [Q, ofBlocks_conjTranspose, conjTranspose_conjTranspose]
    have hZ0_u : Z0 ∈ unitaryGroup (Fin (M + 1) → Bool) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      simp [Z0, ofBlocks_conjTranspose, ofBlocks_mul, ofBlocks_one]
    have hZP : Z0 * P * Z0ᴴ = P := by
      simp [Z0, P, ofBlocks_conjTranspose, ofBlocks_mul]
    have hZQ : Z0 * Q * Z0ᴴ = -Q := by
      simp [Z0, Q, ofBlocks_conjTranspose, ofBlocks_mul, ofBlocks_neg]
    have hPQ_add : P + Q = X := by
      rw [hX_blocks]; simp [P, Q, ofBlocks_add]
    have hPQ_sub : P - Q = Z0 * X * Z0ᴴ := by
      rw [← hPQ_add, Matrix.mul_add, Matrix.add_mul, hZP, hZQ, sub_eq_add_neg]
    have hsub_psd : (P - Q).PosSemidef := by
      rw [hPQ_sub]; exact hX.mul_mul_conjTranspose_same Z0
    have hbcl := ballCarlenLieb_q2 hP_H hQ_H (hPQ_add ▸ hX) hsub_psd hZ0_u hZP hZQ
    rw [hPQ_add] at hbcl
    -- Traces of blocks
    set a : ℝ := (A * A).trace.re
    set c : ℝ := (C * C).trace.re
    set b : ℝ := (Bᴴ * B).trace.re
    have ha0 : 0 ≤ a := by
      have h : (A * A).PosSemidef := by
        have := Matrix.posSemidef_conjTranspose_mul_self A
        rwa [hA_psd.isHermitian.eq] at this
      exact (Complex.nonneg_iff.mp h.trace_nonneg).1
    have hc0 : 0 ≤ c := by
      have h : (C * C).PosSemidef := by
        have := Matrix.posSemidef_conjTranspose_mul_self C
        rwa [hC_psd.isHermitian.eq] at this
      exact (Complex.nonneg_iff.mp h.trace_nonneg).1
    have hb0 : 0 ≤ b :=
      (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self B).trace_nonneg).1
    have hBr_tr : (Br * Br).trace.re = b := by rw [hBr2]
    have hBl_tr : (Bl * Bl).trace.re = b := by rw [hBl2, Matrix.trace_mul_comm]
    have hP2 : P * P = ofBlocks (A * A) 0 0 (C * C) := by simp [P, ofBlocks_mul]
    have hQ2 : Q * Q = ofBlocks (B * Bᴴ) 0 0 (Bᴴ * B) := by simp [Q, ofBlocks_mul]
    have hX2_tr : (X * X).trace.re = a + c + 2 * b := by
      rw [hX_blocks, ofBlocks_mul, ofBlocks_trace, trace_add, trace_add, Complex.add_re,
        Complex.add_re, Complex.add_re, Matrix.trace_mul_comm B Bᴴ]
      ring
    have hP2_tr : (P * P).trace.re = a + c := by
      rw [hP2, ofBlocks_trace, Complex.add_re]
    have hQ2_tr : (Q * Q).trace.re = 2 * b := by
      rw [hQ2, ofBlocks_trace, Complex.add_re, Matrix.trace_mul_comm B Bᴴ]; ring
    -- Express `phiEnt P` and `phiEnt Q` in terms of `A, C, Br, Bl`
    have hphiP : phiEnt P =
        phiEnt A + phiEnt C + (a * Real.log a + c * Real.log c - (a + c) * Real.log (a + c)) := by
      have hA2_H : (A * A).IsHermitian := by
        unfold Matrix.IsHermitian; rw [conjTranspose_mul, hA_psd.isHermitian.eq]
      have hC2_H : (C * C).IsHermitian := by
        unfold Matrix.IsHermitian; rw [conjTranspose_mul, hC_psd.isHermitian.eq]
      simp only [phiEnt_eq_neg_entropy_sub]
      rw [hP2, ofBlocks_trace, Complex.add_re, vonNeumannEntropy_ofBlocks_diag hA2_H hC2_H]
      ring
    have hphiQ : phiEnt Q = phiEnt Br + phiEnt Bl - 2 * b * Real.log 2 := by
      have hBBH_H : (B * Bᴴ).IsHermitian :=
        (by simpa using Matrix.posSemidef_conjTranspose_mul_self Bᴴ :
          (B * Bᴴ).PosSemidef).isHermitian
      have hBHB_H : (Bᴴ * B).IsHermitian :=
        (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian
      simp only [phiEnt_eq_neg_entropy_sub]
      rw [hQ2, ofBlocks_trace, Complex.add_re, vonNeumannEntropy_ofBlocks_diag hBBH_H hBHB_H,
        hBr2, hBl2, Matrix.trace_mul_comm B Bᴴ]
      by_cases hb0' : b = 0
      · have htr0 : (Bᴴ * B).trace.re = 0 := hb0'
        rw [htr0, hb0']; simp
      · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb0')
        change -((B * Bᴴ).vonNeumannEntropy + (Bᴴ * B).vonNeumannEntropy) -
            (b + b) * Real.log (b + b) =
          -(Bᴴ * B).vonNeumannEntropy - b * Real.log b +
            (-(B * Bᴴ).vonNeumannEntropy - b * Real.log b) - 2 * b * Real.log 2
        have h2b : b + b = 2 * b := by ring
        rw [h2b, Real.log_mul (by norm_num) (ne_of_gt hb_pos)]
        ring
    -- Apply induction hypothesis to `A, C, Br, Bl`
    have ihA := quantum_lsi2 M A hA_psd
    have ihC := quantum_lsi2 M C hC_psd
    have ihBr := quantum_lsi2 M Br hBr_psd
    have ihBl := quantum_lsi2 M Bl hBl_psd
    rw [hBr_tr] at ihBr
    rw [hBl_tr] at ihBl
    -- Bound qubit-0 Dirichlet form: `(√a - √c)^2 + 4 b ≤ 2 * dirichletForm (M + 1) 0 X`
    have hdir0 : (Real.sqrt a - Real.sqrt c) ^ 2 + 4 * b ≤ 2 * dirichletForm (M + 1) 0 X := by
      unfold dirichletForm
      rw [hX_H.eq, hX2_tr]
      have hphi0_tr : (X * (singleQubitCompleteDepolarizing (M + 1) 0).apply X).trace.re =
          (1 / 2) * (a + c) + (A * C).trace.re := by
        rw [hX_blocks, apply_depol0_ofBlocks, ofBlocks_mul, ofBlocks_trace]
        simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul, Matrix.mul_add, trace_add,
          trace_smul, smul_eq_mul]
        have h12 : ∀ z : ℂ, ((2 : ℂ)⁻¹ * z).re = (1 / 2 : ℝ) * z.re := fun z => by
          have : (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by norm_num
          rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        simp only [Complex.add_re, h12, Matrix.trace_mul_comm C A]
        change (1 / 2) * (a + (A * C).trace.re) + (1 / 2) * ((A * C).trace.re + c) =
          (1 / 2) * (a + c) + (A * C).trace.re
        ring
      rw [hphi0_tr]
      -- Cauchy–Schwarz: `(A * C).trace.re ≤ √a * √c`
      have hAC_cs : (A * C).trace.re ≤ Real.sqrt a * Real.sqrt c := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq
          (Finset.univ : Finset ((Fin M → Bool) × (Fin M → Bool)))
          (fun p => ‖A p.1 p.2‖) (fun p => ‖C p.2 p.1‖)
        have hle1 : (A * C).trace.re ≤
            ∑ p : (Fin M → Bool) × (Fin M → Bool), ‖A p.1 p.2‖ * ‖C p.2 p.1‖ := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum,
            Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          exact (Complex.re_le_norm _).trans (by rw [norm_mul])
        have hA_sq : ∑ p : (Fin M → Bool) × (Fin M → Bool), ‖A p.1 p.2‖ ^ 2 = a := by
          simp only [Fintype.sum_prod_type, ← Complex.normSq_eq_norm_sq,
            sum_normSq_eq_trace_sq hA_psd.isHermitian]
          rfl
        have hC_sq : ∑ p : (Fin M → Bool) × (Fin M → Bool), ‖C p.2 p.1‖ ^ 2 = c := by
          simp only [Fintype.sum_prod_type, ← Complex.normSq_eq_norm_sq]
          rw [Finset.sum_comm, sum_normSq_eq_trace_sq hC_psd.isHermitian]
        rw [hA_sq, hC_sq] at hcs
        have hsum_nn : 0 ≤ ∑ p : (Fin M → Bool) × (Fin M → Bool), ‖A p.1 p.2‖ * ‖C p.2 p.1‖ :=
          Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have hsq_rhs : (Real.sqrt a * Real.sqrt c) ^ 2 = a * c := by
          rw [mul_pow, Real.sq_sqrt ha0, Real.sq_sqrt hc0]
        have hsum_le : ∑ p : (Fin M → Bool) × (Fin M → Bool), ‖A p.1 p.2‖ * ‖C p.2 p.1‖ ≤
            Real.sqrt a * Real.sqrt c := by
          nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg c)]
        exact hle1.trans hsum_le
      have hsq_ac : (Real.sqrt a - Real.sqrt c) ^ 2 = a + c - 2 * (Real.sqrt a * Real.sqrt c) := by
        rw [sub_sq, Real.sq_sqrt ha0, Real.sq_sqrt hc0]; ring
      linarith
    -- Bound qubit-`m.succ` Dirichlet forms via polar decomposition
    have hdir_succ : ∀ m : Fin M,
        dirichletForm M m A + dirichletForm M m C +
          dirichletForm M m Br + dirichletForm M m Bl ≤
        dirichletForm (M + 1) m.succ X := by
      intro m
      have hpol := (dirichletForm_polar_le M m B).1
      have hX_succ : dirichletForm (M + 1) m.succ X =
          dirichletForm M m A + dirichletForm M m C + 2 * dirichletForm M m B := by
        unfold dirichletForm
        rw [hX_H.eq, hX_blocks, apply_depolSucc_ofBlocks, ofBlocks_mul, ofBlocks_mul,
          ofBlocks_trace, ofBlocks_trace, hA_psd.isHermitian.eq, hC_psd.isHermitian.eq]
        have hBH_apply : (singleQubitCompleteDepolarizing M m).apply Bᴴ =
            ((singleQubitCompleteDepolarizing M m).apply B)ᴴ := by
          rw [apply_singleQubitCompleteDepolarizing_eq_sum',
            apply_singleQubitCompleteDepolarizing_eq_sum', conjTranspose_smul, conjTranspose_sum]
          have h14 : star (4 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
          rw [h14]
          congr 1
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [conjTranspose_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [hBH_apply]
        have hcross_re : (B * ((singleQubitCompleteDepolarizing M m).apply B)ᴴ).trace.re =
            (Bᴴ * (singleQubitCompleteDepolarizing M m).apply B).trace.re := by
          have h1 : (Bᴴ * (singleQubitCompleteDepolarizing M m).apply B)ᴴ =
              ((singleQubitCompleteDepolarizing M m).apply B)ᴴ * B := by
            rw [conjTranspose_mul, conjTranspose_conjTranspose]
          rw [Matrix.trace_mul_comm B, ← h1, Matrix.trace_conjTranspose, Complex.star_def,
            Complex.conj_re]
        simp only [trace_add, Complex.add_re, Matrix.trace_mul_comm B Bᴴ, hcross_re]
        ring
      linarith
    have hsum_succ : ∑ m : Fin (M + 1), dirichletForm (M + 1) m X =
        dirichletForm (M + 1) 0 X + ∑ m : Fin M, dirichletForm (M + 1) m.succ X :=
      Fin.sum_univ_succ _
    have hsum_blocks : (∑ m : Fin M, dirichletForm M m A) + (∑ m : Fin M, dirichletForm M m C) +
        (∑ m : Fin M, dirichletForm M m Br) + (∑ m : Fin M, dirichletForm M m Bl) ≤
        ∑ m : Fin M, dirichletForm (M + 1) m.succ X := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun m _ => hdir_succ m
    have hscalar := one_qubit_lsi_scalar ha0 hc0
    rw [hX2_tr, hsum_succ]
    rw [hphiP, hphiQ, hQ2_tr] at hbcl
    push_cast
    linarith


end Papers.arxiv_2208_09178

end
