module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Geng, Shoumin Liu, Xumin Wang,
   "Characteristic polynomials and finitely dimensional representations of simple Lie Algebras",
   arXiv:2211.00979, https://arxiv.org/abs/2211.00979. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.LieCharPoly.Basic
public import PaperLib.Algebra.LieCharPoly.DynkinRootMultiplicities
public import PaperLib.Algebra.LieCharPoly.LinearFactors
public import PaperLib.Algebra.LieCharPoly.Sl2CharPoly
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2211_00979.Section2
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.GraphAutomorphism
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.Root.Generators
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan
public import TauCeti.Algebra.Lie.Sl2.Standard
public import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
public import TauCeti.Algebra.Lie.SpecialLinear.Character
public import TauCeti.Algebra.Lie.SpecialLinear.Diagonal
public import TauCeti.Algebra.Lie.Weights.Chevalley.System
public import TauCeti.Algebra.Lie.Weights.Sl2System
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.BaseChange
public import TauCeti.RepresentationTheory.Spin.HalfSpin.Basic
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Even
public import TauCeti.RepresentationTheory.Spin.Polarization.TypeD.Representation

import PaperLib.Algebra.Lie.Generation
import PaperLib.Algebra.Lie.UnitarySimple
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basis
import TauCeti.Algebra.Lie.Orthogonal.TypeD.DiagonalCartan
import TauCeti.Algebra.Lie.Orthogonal.TypeD.Killing
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.SpecialLinear.Root.Basis
import TauCeti.Algebra.Lie.Weights.Automorphism
import TauCeti.Algebra.Lie.Weights.Dimension
import TauCeti.Algebra.Lie.Weights.Reflection
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Pi
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Killing
import TauCeti.RepresentationTheory.Spin.HalfSpin.Weight
import TauCeti.RepresentationTheory.Spin.Polarization.TypeD.CartanWeights
import TauCeti.RepresentationTheory.Spin.Weight

/-!
# Errata Counterexamples for arXiv:2211.00979

Compiling genuine-carrier counterexamples (satisfying all standing assumptions of each claim)
refuting every mathematically false compiled claim in `main.tex`
(Section 2, lines 492–535, and Section 5, lines 733–833) of Amin Geng, Shoumin Liu, and Xumin
Wang, *Characteristic polynomials and finitely dimensional representations of simple Lie Algebras*
(`arXiv:2211.00979`), proved under standard Lean axioms.

## Main declarations

* `errata_cor2_3_counterexample`: refutes Corollary 2.3 (`D` vs `D⁻¹`).
* `errata_thm2_4_counterexample`: refutes Theorem 2.4 (`Aut(g)` invariance).
* `errata_cor2_5_i_counterexample`: refutes Corollary 2.5(i) (`O(8, ℂ)`).
* `errata_cor2_5_ii_sl2System_counterexample`, `errata_cor2_5_ii_chevalley_counterexample`,
  `errata_cor2_5_ii_weylAut_sign`: refutes Corollary 2.5(ii).
* `errata_thm5_1_counterexample`, `errata_thm5_1_embedding_counterexample`: refutes Theorem 5.1
  Eq. (5.1) (adjoint and explicit `sl(2, ℂ)`-embedding forms).
* Theorem 5.4 and Table 1 counterexamples (`Aₙ`, `Bₙ`, `Cₙ`, `G₂`, `F₄`, `E₆`, `E₇`, `E₈`),
  including `errata_table1_charPoly_counterexample` for all 11 erroneous Table 1 rows.
-/

public section

namespace Papers.arxiv_2211_00979

open LieAlgebra LieModule
open scoped BigOperators Matrix

/-! ### 1. Section 2 Errata: Corollary 2.3 and Theorem 2.4 -/

section Section2Errata

open LieAlgebra.SpecialLinear

/-- **Counterexample to Corollary 2.3 (`main.tex` line 493)**:
for `g = sl (Fin 2) ℂ` and `V = TauCeti.Sl2Std ℂ 1` with `B₁ = sl2StandardBasis ℂ` and
`B₂ = 2 • B₁` (`D = diag(1, 2, 2, 2)`), `z = (2, -1, 0, 0)` lies in
`def2_1_projectiveSpectrum g V B₂` but not `(· ᵥ* D) '' def2_1_projectiveSpectrum g V B₁`. -/
theorem errata_cor2_3_counterexample :
    let g := SpecialLinear.sl (Fin 2) ℂ; let V := TauCeti.Sl2Std ℂ 1
    let B₁ := sl2StandardBasis ℂ
    let B₂ := B₁.unitsSMul (fun _ ↦ Units.mk0 (2 : ℂ) two_ne_zero)
    let P : Matrix (Fin 3) (Fin 3) ℂ := (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    let D : Matrix (Option (Fin 3)) (Option (Fin 3)) ℂ := Matrix.charPolyBlockMatrix P
    IsSimple ℂ g ∧ (∀ i, B₂ i = ∑ j, P i j • B₁ j) ∧
      def2_1_projectiveSpectrum g V B₂ ≠
        (fun w ↦ Matrix.vecMul w D) '' def2_1_projectiveSpectrum g V B₁ := by
  intro g V B₁ B₂ P D
  have hP : ∀ i, B₂ i = ∑ j, P i j • B₁ j := fun i ↦ by
    rw [show B₂ i = (2 : ℂ) • B₁ i from by simp [B₂, Module.Basis.unitsSMul_apply]]
    simp [P, Matrix.one_apply, smul_eq_mul]
  refine ⟨isSimple_sl_fin_two ℂ, hP, ?_⟩
  let z : Option (Fin 3) → ℂ := fun x ↦ match x with | none => 2 | some 0 => -1 | some _ => 0
  have hz_mem : z ∈ def2_1_projectiveSpectrum g V B₂ := by
    rw [mem_def2_1_projectiveSpectrum_iff_det, LinearMap.det_eq_zero_iff_ker_ne_bot,
      Submodule.ne_bot_iff]
    refine ⟨TauCeti.Sl2Std.basis ℂ 1 0, LinearMap.mem_ker.mpr ?_,
      (TauCeti.Sl2Std.basis ℂ 1).ne_zero 0⟩
    simp only [z, Fin.sum_univ_three, B₂, Module.Basis.unitsSMul_apply, zero_smul, add_zero,
      neg_smul, one_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    change (2 : ℂ) • TauCeti.Sl2Std.basis ℂ 1 0 -
        ⁅(2 : ℂ) • sl2StandardBasis ℂ 0, TauCeti.Sl2Std.basis ℂ 1 0⁆ = 0
    rw [smul_lie, sl2StandardBasis_zero, ← TauCeti.slFinTwoBasis_two,
      TauCeti.Sl2Std.lie_slFinTwoBasis_two, TauCeti.Sl2Std.diag_basis]; simp [sub_self]
  have hz_not_mem : z ∉ (fun w ↦ Matrix.vecMul w D) '' def2_1_projectiveSpectrum g V B₁ := by
    rintro ⟨w, hw, hwD⟩
    have hw_none : w none = 2 := by
      simpa [D, Matrix.vecMul_charPolyBlockMatrix_none, z] using congrFun hwD none
    have hw_val (j : Fin 3) : w (some j) = 2⁻¹ * z (some j) := by
      have h : w (some j) * 2 = z (some j) := by
        simpa [D, Matrix.vecMul_charPolyBlockMatrix_some, P, Matrix.one_apply] using
          congrFun hwD (some j)
      linear_combination h / 2
    rw [mem_def2_1_projectiveSpectrum_iff_det] at hw
    let T : Module.End ℂ V :=
      w none • LinearMap.id + ∑ i : Fin 3, w (some i) • LieModule.toEnd ℂ g V (B₁ i)
    let c := TauCeti.Sl2Std.basis ℂ 1
    have hT : ∀ j : Fin 2, T (c j) = (if j = 0 then (3 / 2 : ℂ) else 5 / 2) • c j := fun j ↦ by
      simp only [T, Fin.sum_univ_three, hw_none, hw_val, z, mul_zero, zero_smul, add_zero,
        mul_neg, mul_one, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        toEnd_apply_apply]
      change (2 : ℂ) • c j + -(2⁻¹ : ℂ) • ⁅B₁ 0, c j⁆ = _
      rw [show B₁ 0 = TauCeti.slFinTwoBasis ℂ 2 from by simp [B₁, TauCeti.slFinTwoBasis_two],
        TauCeti.Sl2Std.lie_slFinTwoBasis_two, TauCeti.Sl2Std.diag_basis]
      fin_cases j <;> simp [c] <;> module
    have hmat : LinearMap.toMatrix c c T = Matrix.diagonal ![(3 / 2 : ℂ), (5 / 2 : ℂ)] := by
      ext i j; rw [LinearMap.toMatrix_apply, hT j]
      fin_cases j <;> fin_cases i <;> simp [c.repr_self]
    have h0 : LinearMap.det T = 0 := hw
    rw [← LinearMap.det_toMatrix c T, hmat, Matrix.det_diagonal, Fin.prod_univ_two] at h0
    norm_num at h0
  intro heq; exact hz_not_mem (heq ▸ hz_mem)

private def slNegTranspose (n : Type*) [Fintype n] [DecidableEq n] :
    SpecialLinear.sl n ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl n ℂ where
  toFun X := ⟨-X.1ᵀ, by simp [show Matrix.trace X.1 = 0 from LinearMap.mem_ker.mp X.2]⟩
  map_add' _ _ := Subtype.ext (by ext i j; simp [add_comm])
  map_smul' _ _ := Subtype.ext (by simp)
  map_lie' {x y} := Subtype.ext (by
    change -(x.1 * y.1 - y.1 * x.1)ᵀ = (-x.1ᵀ) * (-y.1ᵀ) - (-y.1ᵀ) * (-x.1ᵀ)
    simp [Matrix.transpose_sub, Matrix.transpose_mul])
  invFun X := ⟨-X.1ᵀ, by simp [show Matrix.trace X.1 = 0 from LinearMap.mem_ker.mp X.2]⟩
  left_inv _ := Subtype.ext (by simp); right_inv _ := Subtype.ext (by simp)

private theorem coe_slNegTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (X : SpecialLinear.sl n ℂ) : (slNegTranspose n X : Matrix n n ℂ) = -(X : Matrix n n ℂ)ᵀ := rfl

private lemma eval_sum_basis_repr {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V]
    [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V] {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℂ g) (X₀ : g) (z : Option ι → ℂ) (hz : ∀ i, z (some i) = B.repr X₀ i) :
    (∑ i, z (some i) • LieModule.toEnd ℂ g V (B i)) = LieModule.toEnd ℂ g V X₀ := by
  simp_rw [hz, ← map_smul, ← map_sum, Module.Basis.sum_repr]

/-- **Counterexample to Theorem 2.4 (`main.tex` lines 501–522)**:
for `g = sl (Fin 3) ℂ` acting on `Fin 3 → ℂ` with `B = Module.finBasis ℂ g` and outer
automorphism `τ(X) = -Xᵀ`, `def2_1_charPoly g (Fin 3 → ℂ) (B.map τ.toLinearEquiv) ≠
def2_1_charPoly g (Fin 3 → ℂ) B`. -/
theorem errata_thm2_4_counterexample :
    let g := SpecialLinear.sl (Fin 3) ℂ; let V := Fin 3 → ℂ; let B := Module.finBasis ℂ g
    IsSimple ℂ g ∧ ∃ τ : g ≃ₗ⁅ℂ⁆ g,
      (∀ X : g, (τ X : Matrix (Fin 3) (Fin 3) ℂ) = -(X : Matrix (Fin 3) (Fin 3) ℂ)ᵀ) ∧
      def2_1_charPoly g V (B.map τ.toLinearEquiv) ≠ def2_1_charPoly g V B := by
  intro g V B
  refine ⟨LieAlgebra.SpecialLinear.isSimple_sl (by simp), slNegTranspose (Fin 3),
    coe_slNegTranspose, ?_⟩
  let τ := slNegTranspose (Fin 3)
  let X₀ : g := singleSubSingle (0 : Fin 3) 1 1 + singleSubSingle (0 : Fin 3) 2 1
  have hX₀ : (X₀ : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.diagonal ![(2 : ℂ), -1, -1] := by
    ext i j; change (singleSubSingle (0 : Fin 3) 1 (1 : ℂ)).1 i j +
      (singleSubSingle (0 : Fin 3) 2 (1 : ℂ)).1 i j = Matrix.diagonal ![(2 : ℂ), -1, -1] i j
    rw [val_singleSubSingle, val_singleSubSingle]; fin_cases i <;> fin_cases j <;> simp; norm_num
  let z : Option (Fin (Module.finrank ℂ g)) → ℂ := fun x ↦ match x with
    | none => 2 | some i => B.repr X₀ i
  have hτX₀ : τ X₀ = -X₀ := by
    ext i j; rw [coe_slNegTranspose, Matrix.neg_apply, Matrix.transpose_apply]
    change -(X₀.1 j i) = -(X₀.1 i j); rw [hX₀]; fin_cases i <;> fin_cases j <;> simp
  have hev_lhs : MvPolynomial.eval z (def2_1_charPoly g V (B.map τ.toLinearEquiv)) = 0 := by
    rw [def2_1_eval_charPoly_eq_det, eval_sum_basis_repr (B.map τ.toLinearEquiv) (τ X₀) z fun k ↦
      by simp only [z, Module.Basis.map_repr, LinearEquiv.trans_apply]
         rw [show τ X₀ = τ.toLinearEquiv X₀ from rfl, LinearEquiv.symm_apply_apply]]
    rw [hτX₀, map_neg, LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
    let e0 : V := Pi.single (0 : Fin 3) (1 : ℂ)
    refine ⟨e0, LinearMap.mem_ker.mpr ?_, fun h ↦ absurd (congrFun h 0) (by simp [e0, V])⟩
    ext i; change (2 : ℂ) * e0 i + (-((X₀ : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ e0)) i = 0
    rw [hX₀]; fin_cases i <;> simp [e0]
  have hev_rhs : MvPolynomial.eval z (def2_1_charPoly g V B) = 4 := by
    rw [def2_1_eval_charPoly_eq_det, eval_sum_basis_repr B X₀ z fun _ ↦ rfl]
    let c := Pi.basisFun ℂ (Fin 3)
    have hmat : LinearMap.toMatrix c c (z none • (LinearMap.id : Module.End ℂ V) +
        LieModule.toEnd ℂ g V X₀) = Matrix.diagonal ![(4 : ℂ), 1, 1] := by
      ext i j; rw [LinearMap.toMatrix_apply]
      change ((2 : ℂ) • c j + (X₀ : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ c j) i = _
      rw [hX₀]; fin_cases i <;> fin_cases j <;> simp [c] <;> norm_num
    rw [← LinearMap.det_toMatrix c, hmat, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  intro heq; have hev := congrArg (MvPolynomial.eval z) heq
  rw [hev_lhs, hev_rhs] at hev; norm_num at hev

end Section2Errata

/-! ### 2. Section 2 Errata: Corollary 2.5(i) (`O(8, ℂ)` on half-spin representation) -/

section Cor2_5_i

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma cor2_5_i_hCartan_action (i : Fin 4) (s : Finset (Fin 4)) (hs : Even s.card) :
    let P := TauCeti.splitEvenPolarization ℂ 4; let b := TauCeti.splitEvenBasis ℂ 4
    ((P.typeDSpinPlusLieRep b (TauCeti.splitEvenPolarization_line ℂ 4)
        ((TauCeti.typeDDiagonalCartanBasis (K := ℂ) (ι := Fin 4) i :
          TauCeti.typeDDiagonalCartan ℂ (Fin 4)) : LieAlgebra.Orthogonal.typeD (Fin 4) ℂ)
        ⟨b.ExteriorAlgebra s, (TauCeti.basis_mem_spinPlus_iff P b s).mpr hs⟩ :
        TauCeti.spinPlus (TauCeti.splitEvenForm ℂ 4) P) : ExteriorAlgebra ℂ P.W) =
      TauCeti.spinWeight ℂ s i • b.ExteriorAlgebra s := by
  intro P b
  rw [TauCeti.SpinPolarizationData.coe_typeDSpinPlusLieRep_apply,
    TauCeti.SpinPolarizationData.typeDSpinLieRep_apply_cartan_exteriorBasis,
    TauCeti.typeDWeightEquiv_apply]
  simp only [TauCeti.coe_typeDDiagonalCartanBasis_apply, TauCeti.typeDDiagonalMatrix_apply,
    ↓reduceIte, TauCeti.typeDDiagonalValue_inl, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ]

private lemma cor2_5_i_spinPlus_eval_helper {ι V0 : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [AddCommGroup V0] [Module ℂ V0] {Q : QuadraticForm ℂ V0}
    (P : TauCeti.SpinPolarizationData Q) [FiniteDimensional ℂ (TauCeti.spinPlus Q P)]
    (b : Module.Basis ι ℂ P.W) (hline : P.line = ⊥)
    (hact : ∀ (i : ι) (s : Finset ι) (hs : Even s.card),
      ((P.typeDSpinPlusLieRep b hline ((TauCeti.typeDDiagonalCartanBasis (K := ℂ) (ι := ι) i :
        TauCeti.typeDDiagonalCartan ℂ ι) : LieAlgebra.Orthogonal.typeD ι ℂ)
        ⟨b.ExteriorAlgebra s, (TauCeti.basis_mem_spinPlus_iff P b s).mpr hs⟩ :
        TauCeti.spinPlus Q P) : ExteriorAlgebra ℂ P.W) =
        TauCeti.spinWeight ℂ s i • b.ExteriorAlgebra s)
    (d : Module.Basis {s : Finset ι // Even s.card} ℂ (TauCeti.spinPlus Q P))
    (hd : ∀ s, d s = ⟨b.ExteriorAlgebra s.1, (TauCeti.basis_mem_spinPlus_iff P b s.1).mpr s.2⟩)
    (c : ι) (τ : LieAlgebra.Orthogonal.typeD ι ℂ ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.typeD ι ℂ)
    {ιg : Type*} [Fintype ιg] (B : Module.Basis ιg ℂ (LieAlgebra.Orthogonal.typeD ι ℂ))
    (hτ_cartan : ∀ i : ι,
      τ ((TauCeti.typeDDiagonalCartanBasis (K := ℂ) (ι := ι) i :
          TauCeti.typeDDiagonalCartan ℂ ι) : LieAlgebra.Orthogonal.typeD ι ℂ) =
        (if i = c then (-1 : ℂ) else 1) •
          ((TauCeti.typeDDiagonalCartanBasis (K := ℂ) (ι := ι) i :
            TauCeti.typeDDiagonalCartan ℂ ι) : LieAlgebra.Orthogonal.typeD ι ℂ))
    (hcard4 : Fintype.card ι = 4) :
    let rep := P.typeDSpinPlusLieRep b hline
    let _ := LieRingModule.compLieHom (TauCeti.spinPlus Q P) rep
    let _ := LieModule.compLieHom (TauCeti.spinPlus Q P) rep
    def2_1_charPoly (LieAlgebra.Orthogonal.typeD ι ℂ) (TauCeti.spinPlus Q P)
        (B.map τ.toLinearEquiv) ≠
      def2_1_charPoly (LieAlgebra.Orthogonal.typeD ι ℂ) (TauCeti.spinPlus Q P) B := by
  intro rep _ _
  let g := LieAlgebra.Orthogonal.typeD ι ℂ; let V := TauCeti.spinPlus Q P
  let E_idx := {s : Finset ι // Even s.card}
  let hCartan : ι → g := fun i ↦
    ((TauCeti.typeDDiagonalCartanBasis (K := ℂ) (ι := ι) i :
      TauCeti.typeDDiagonalCartan ℂ ι) : g)
  let X₀ : g := ∑ i : ι, hCartan i
  let z : Option ιg → ℂ := fun x ↦ match x with | none => -2 | some k => B.repr X₀ k
  have hrep_cartan : ∀ (i : ι) (s : E_idx),
      LieModule.toEnd ℂ g V (hCartan i) (d s) = TauCeti.spinWeight ℂ s.1 i • d s := fun i s ↦
    Subtype.ext (by rw [hd s, LieModule.toEnd_apply_apply,
      LieRingModule.compLieHom_apply (M := V) (f := rep)]; exact hact i s.1 s.2)
  have hdet_diag : ∀ (X : g) (μ : E_idx → ℂ),
      (∀ s : E_idx, (z none • (LinearMap.id : Module.End ℂ V) +
        LieModule.toEnd ℂ g V X) (d s) = μ s • d s) →
      LinearMap.det (z none • (LinearMap.id : Module.End ℂ V) + LieModule.toEnd ℂ g V X) =
        ∏ s : E_idx, μ s := fun X μ hT ↦ by
    have hmat : LinearMap.toMatrix d d
        (z none • (LinearMap.id : Module.End ℂ V) + LieModule.toEnd ℂ g V X) =
        Matrix.diagonal μ := by
      ext s t; rw [LinearMap.toMatrix_apply, hT t, map_smul, Finsupp.smul_apply, smul_eq_mul,
        d.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases hst : s = t <;> simp [hst, eq_comm]
    rw [← LinearMap.det_toMatrix d, hmat, Matrix.det_diagonal]
  have hev_rhs : MvPolynomial.eval z (def2_1_charPoly g V B) = 0 := by
    rw [def2_1_eval_charPoly_eq_det, eval_sum_basis_repr B X₀ z fun _ ↦ rfl]
    let μ₀ : E_idx → ℂ := fun s ↦ -2 + ∑ i : ι, TauCeti.spinWeight ℂ s.1 i
    rw [hdet_diag X₀ μ₀ fun t ↦ by
      simp only [μ₀, z, X₀, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_sum, LinearMap.sum_apply, hrep_cartan, ← Finset.sum_smul, ← add_smul]]
    have heven : Even (Finset.univ : Finset ι).card := by
      rw [Finset.card_univ, hcard4]; exact ⟨2, rfl⟩
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨Finset.univ, heven⟩ : E_idx)) (by
      simp only [μ₀, TauCeti.spinWeight_of_mem (Finset.mem_univ _), invOf_eq_inv,
        Finset.sum_const, Finset.card_univ, hcard4, nsmul_eq_mul]; norm_num)
  have hev_lhs : MvPolynomial.eval z (def2_1_charPoly g V (B.map τ.toLinearEquiv)) ≠ 0 := by
    rw [def2_1_eval_charPoly_eq_det, eval_sum_basis_repr (B.map τ.toLinearEquiv) (τ X₀) z fun k ↦
      by simp only [z, Module.Basis.map_repr, LinearEquiv.trans_apply]
         rw [show τ X₀ = τ.toLinearEquiv X₀ from rfl, LinearEquiv.symm_apply_apply]]
    let μ : E_idx → ℂ := fun s ↦
      -2 + ∑ i : ι, (if i = c then (-1 : ℂ) else 1) * TauCeti.spinWeight ℂ s.1 i
    rw [hdet_diag (τ X₀) μ fun s ↦ by
      simp only [μ, z, X₀, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_sum, LinearMap.sum_apply]
      have hterm : ∀ i : ι, (LieModule.toEnd ℂ g V (τ (hCartan i))) (d s) =
          ((if i = c then (-1 : ℂ) else 1) * TauCeti.spinWeight ℂ s.1 i) • d s := fun i ↦ by
        dsimp only [hCartan]; rw [hτ_cartan i, map_smul, LinearMap.smul_apply]
        exact (congrArg _ (hrep_cartan i s)).trans (smul_smul _ _ _)
      simp_rw [hterm]; rw [← Finset.sum_smul, ← add_smul], Finset.prod_ne_zero_iff]
    intro s _ hμ
    let sg : ι → ℂ := fun i ↦
      (if i = c then (-1 : ℂ) else 1) * (if i ∈ s.1 then (1 : ℂ) else -1)
    have hsum4 : ∑ i : ι, sg i = 4 := by
      have hμ' : -2 + (2 : ℂ)⁻¹ * ∑ i : ι, sg i = 0 := by
        rw [Finset.mul_sum]; dsimp only [sg]; dsimp only [μ] at hμ
        simp only [TauCeti.spinWeight_apply, invOf_eq_inv] at hμ
        convert hμ using 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
      linear_combination 2 * hμ'
    have hdiff : ∃ i : ι, sg i = -1 := by
      by_contra hcon; push Not at hcon
      have hscard : s.1 = Finset.univ.erase c := by
        ext i; simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
        have hi := hcon i; dsimp [sg] at hi
        by_cases hic : i = c <;> by_cases his : i ∈ s.1 <;> simp_all
      exact (Nat.not_odd_iff_even.mpr s.2)
        (by rw [hscard, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hcard4]
            exact ⟨1, rfl⟩)
    obtain ⟨i₀, hi₀⟩ := hdiff
    have hre : ∑ i ∈ Finset.univ.erase i₀, sg i = 5 := by
      have hadd := Finset.add_sum_erase Finset.univ sg (Finset.mem_univ i₀)
      rw [hi₀] at hadd; linear_combination hsum4 + hadd
    have hle : ‖∑ i ∈ Finset.univ.erase i₀, sg i‖ ≤ 3 := (norm_sum_le _ _).trans_eq <| by
      have hsum1 : ∑ i ∈ Finset.univ.erase i₀, ‖sg i‖ =
          ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp [sg]; split_ifs <;> norm_num
      rw [hsum1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, hcard4]; norm_num
    rw [hre] at hle; norm_num at hle
  intro heq; exact hev_lhs ((congrArg (MvPolynomial.eval z) heq).trans hev_rhs)

/-- **Counterexample to Corollary 2.5(i) (`main.tex` lines 527–531)**:
for `g = typeD (Fin 4) ℂ` (`so₈(ℂ)`) and outer orthogonal matrix `x₀ = typeDGraphMatrix _ ℂ`,
acting via `Ad x₀ = typeDGraphLieEquiv _ ℂ` on the half-spin representation
`V = spinPlus (splitEvenForm ℂ 4) (splitEvenPolarization ℂ 4)`,
`def2_1_charPoly g V (B.map (Ad x₀).toLinearEquiv) ≠ def2_1_charPoly g V B`. -/
theorem errata_cor2_5_i_counterexample :
    let c : Fin 4 := TauCeti.TypeDStd.forkRight 4 (by omega)
    let g := LieAlgebra.Orthogonal.typeD (Fin 4) ℂ
    let x₀ : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ := TauCeti.typeDGraphMatrix c ℂ
    let τ : g ≃ₗ⁅ℂ⁆ g := TauCeti.typeDGraphLieEquiv c ℂ
    let Q := TauCeti.splitEvenForm ℂ 4; let P := TauCeti.splitEvenPolarization ℂ 4
    let V := TauCeti.spinPlus Q P
    let rep :=
      P.typeDSpinPlusLieRep (TauCeti.splitEvenBasis ℂ 4) (TauCeti.splitEvenPolarization_line ℂ 4)
    let _ := LieRingModule.compLieHom V rep; let _ := LieModule.compLieHom V rep
    let B := Module.finBasis ℂ g
    IsSimple ℂ g ∧
      x₀ᵀ * LieAlgebra.Orthogonal.JD (Fin 4) ℂ * x₀ = LieAlgebra.Orthogonal.JD (Fin 4) ℂ ∧
      x₀ * x₀ = 1 ∧ x₀.det = -1 ∧
      (∀ X : g, (τ X : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ) =
        x₀ * (X : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ) * x₀) ∧
      def2_1_charPoly g V (B.map τ.toLinearEquiv) ≠ def2_1_charPoly g V B := by
  intro c g x₀ τ Q P V rep _ _ B
  have hidx : TauCeti.typeDGraphIndex c = Equiv.swap (Sum.inl c) (Sum.inr c) := by
    ext x; rcases x with i | i <;> by_cases hi : i = c <;>
      [ (subst hi; simp [TauCeti.typeDGraphIndex_inl_self]);
        simp [TauCeti.typeDGraphIndex_inl_of_ne c hi, Equiv.swap_apply_of_ne_of_ne, hi];
        (subst hi; simp [TauCeti.typeDGraphIndex_inr_self]);
        simp [TauCeti.typeDGraphIndex_inr_of_ne c hi, Equiv.swap_apply_of_ne_of_ne, hi] ]
  have hdet_x₀ : x₀.det = -1 := by
    have hsub : x₀ = (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ).submatrix
        (Equiv.swap (Sum.inl c) (Sum.inr c)) id := by
      ext s t; simp only [x₀, TauCeti.typeDGraphMatrix_apply, hidx, Matrix.submatrix_apply,
        id_eq, Matrix.one_apply]
    rw [hsub, Matrix.det_permute, Matrix.det_one, mul_one, Equiv.Perm.sign_swap (by simp)]
    norm_num
  refine ⟨TauCeti.TypeDStd.isSimple_typeD 4 (by omega),
    TauCeti.typeDGraphMatrix_orthogonal c ℂ, TauCeti.typeDGraphMatrix_mul_self c ℂ,
    hdet_x₀, fun X ↦ TauCeti.typeDGraphLieEquiv_apply_val c ℂ X, ?_⟩
  let b := TauCeti.splitEvenBasis ℂ 4; let E_idx := {s : Finset (Fin 4) // Even s.card}
  let vEven : E_idx → V := fun s ↦
    ⟨b.ExteriorAlgebra s.1, (TauCeti.basis_mem_spinPlus_iff P b s.1).mpr s.2⟩
  have hvEven_li : LinearIndependent ℂ vEven :=
    (b.ExteriorAlgebra.linearIndependent.comp Subtype.val Subtype.val_injective).of_comp
      (Submodule.subtype (TauCeti.spinPlus Q P))
  have hvEven_span : Submodule.span ℂ (Set.range vEven) = ⊤ := by
    refine eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ ?_
    have hsp : (TauCeti.spinPlus Q P : Submodule ℂ (ExteriorAlgebra ℂ P.W)) ≤
        (Submodule.span ℂ (Set.range vEven)).map (Submodule.subtype _) := by
      rw [← TauCeti.iSup_spinWeightSpace_even_eq_spinPlus (b := b), Submodule.map_span]
      refine iSup₂_le fun s hs ↦ ?_
      rw [TauCeti.spinWeightSpace_spinWeight, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨vEven ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩, rfl⟩
    obtain ⟨y, hy_span, hy_eq⟩ := Submodule.mem_map.mp (hsp hx)
    exact (Subtype.ext hy_eq : y = ⟨x, hx⟩) ▸ hy_span
  let d : Module.Basis E_idx ℂ V := Module.Basis.mk hvEven_li (le_of_eq hvEven_span.symm)
  have hτ_cartan : ∀ i : Fin 4,
      τ ((TauCeti.typeDDiagonalCartanBasis (K := ℂ) (ι := Fin 4) i :
          TauCeti.typeDDiagonalCartan ℂ (Fin 4)) : g) =
        (if i = c then (-1 : ℂ) else 1) •
          ((TauCeti.typeDDiagonalCartanBasis (K := ℂ) (ι := Fin 4) i :
            TauCeti.typeDDiagonalCartan ℂ (Fin 4)) : g) := fun i ↦ by
    apply Subtype.ext; ext a b'; rw [TauCeti.typeDGraphLieEquiv_apply_apply, hidx]
    simp only [TauCeti.coe_typeDDiagonalCartanBasis_apply, SetLike.val_smul,
      Matrix.smul_apply, smul_eq_mul, TauCeti.typeDDiagonalMatrix_apply,
      (Equiv.swap (Sum.inl c) (Sum.inr c)).injective.eq_iff]
    by_cases hab : a = b'
    · subst hab; by_cases hic : i = c <;> simp only [hic, ↓reduceIte] <;>
        (rcases a with j | j <;> by_cases hj : j = c <;> simp [hj, hic, Ne.symm,
          Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne])
    · simp [hab]
  exact cor2_5_i_spinPlus_eval_helper P b (TauCeti.splitEvenPolarization_line ℂ 4)
    cor2_5_i_hCartan_action d (fun s ↦ Module.Basis.mk_apply _ _ s) c τ B hτ_cartan
    (Fintype.card_fin 4)

end Cor2_5_i

/-! ### 3. Section 2 Errata: Corollary 2.5(ii) (root scaling and Chevalley signs) -/

section Cor2_5_ii

open LieAlgebra.SpecialLinear

private lemma single_mem_rootSpace_diagonal (r : ℕ) {i j : Fin (r + 1)} (hij : i ≠ j) :
    single i j hij (1 : ℂ) ∈
      rootSpace (TauCeti.specialLinearDiagonalCartan r ℂ)
        (TauCeti.specialLinearEpsilon r ℂ i - TauCeti.specialLinearEpsilon r ℂ j) := by
  rw [LieModule.mem_genWeightSpace]; intro h; refine ⟨1, ?_⟩
  simp only [pow_one, LinearMap.sub_apply, Pi.sub_apply, LieModule.toEnd_apply_apply]
  have hdiag := (TauCeti.mem_specialLinearDiagonalCartan_iff r ℂ h.1).mp h.2
  change ⁅h.1, single i j hij (1 : ℂ)⁆ - (TauCeti.specialLinearEpsilon r ℂ i h -
      TauCeti.specialLinearEpsilon r ℂ j h) • single i j hij (1 : ℂ) = 0
  rw [lie_single_of_isDiag hdiag hij 1, TauCeti.specialLinearEpsilon_apply,
    TauCeti.specialLinearEpsilon_apply, sub_self]

private noncomputable def slRootWeight (r : ℕ) {i j : Fin (r + 1)} (hij : i ≠ j) :
    Weight ℂ (TauCeti.specialLinearDiagonalCartan r ℂ) (sl (Fin (r + 1)) ℂ) :=
  ⟨TauCeti.specialLinearEpsilon r ℂ i - TauCeti.specialLinearEpsilon r ℂ j, fun hbot ↦ by
    have hm := single_mem_rootSpace_diagonal r hij
    change _ ∈ genWeightSpace _ _ at hm; rw [hbot] at hm
    simpa using congrArg (fun x : sl (Fin (r + 1)) ℂ ↦ (x : Matrix (Fin (r + 1)) _ ℂ) i j)
      ((LieSubmodule.mem_bot _).mp hm)⟩

private lemma slRootWeight_apply (r : ℕ) {i j : Fin (r + 1)} (hij : i ≠ j)
    (h : TauCeti.specialLinearDiagonalCartan r ℂ) :
    slRootWeight r hij h =
      TauCeti.specialLinearEpsilon r ℂ i h - TauCeti.specialLinearEpsilon r ℂ j h := rfl

private lemma mem_slDiagCartan_singleSubSingle (r : ℕ) (i j : Fin (r + 1)) :
    singleSubSingle i j (1 : ℂ) ∈ TauCeti.specialLinearDiagonalCartan r ℂ :=
  (TauCeti.mem_specialLinearDiagonalCartan_iff r ℂ _).mpr fun a b hab ↦ by
    simp [val_singleSubSingle, show ¬ (i = a ∧ i = b) from fun h ↦ hab (h.1.symm.trans h.2),
      show ¬ (j = a ∧ j = b) from fun h ↦ hab (h.1.symm.trans h.2)]

private lemma slRootWeight_isNonZero (r : ℕ) {i j : Fin (r + 1)} (hij : i ≠ j) :
    (slRootWeight r hij).IsNonZero := fun hz ↦ by
  have hval := congrFun hz ⟨singleSubSingle i j 1, mem_slDiagCartan_singleSubSingle r i j⟩
  simp only [slRootWeight_apply, TauCeti.specialLinearEpsilon_apply, val_singleSubSingle,
    Matrix.sub_apply, Matrix.single_apply, hij, hij.symm, Pi.zero_apply] at hval; norm_num at hval

private noncomputable def slRoot (r : ℕ) {i j : Fin (r + 1)} (hij : i ≠ j) :
    (TauCeti.specialLinearDiagonalCartan r ℂ).root :=
  ⟨slRootWeight r hij, Finset.mem_filter.mpr ⟨Finset.mem_univ _, slRootWeight_isNonZero r hij⟩⟩

private lemma neg_slRootWeight (r : ℕ) {i j : Fin (r + 1)} (hij : i ≠ j) :
    -slRootWeight r hij = slRootWeight r hij.symm := by
  ext h; simp [slRootWeight_apply, sub_eq_add_neg]

private lemma diag_single_apply {n : ℕ} (x y : Fin n) :
    Matrix.single x x (1 : ℂ) y y = if y = x then (1 : ℂ) else 0 := by
  simp [Matrix.single_apply, eq_comm]

private lemma sl_weight_pair_existsUnique (r : ℕ)
    (α : Weight ℂ (TauCeti.specialLinearDiagonalCartan r ℂ) (sl (Fin (r + 1)) ℂ))
    (hα : α.IsNonZero) :
    ∃! p : {p : Fin (r + 1) × Fin (r + 1) // p.1 ≠ p.2}, α = slRootWeight r p.2 := by
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦
    α.2 (LieSubmodule.toSubmodule_injective h)
  let B := TauCeti.specialLinearRootBasis r ℂ
  obtain ⟨p, hp⟩ : ∃ p, B.repr v p ≠ 0 := by
    by_contra hcon; push Not at hcon; apply hv0; rw [← B.sum_repr v]; simp [hcon]
  have hw_eq : (α : TauCeti.specialLinearDiagonalCartan r ℂ → ℂ) =
      TauCeti.specialLinearRootBasisWeight p := by
    have _ : IsSimple ℂ (sl (Fin (r + 1)) ℂ) := by
      rcases le_or_gt 1 r with hr | hr
      · exact LieAlgebra.SpecialLinear.isSimple_sl (by simp; omega)
      · obtain rfl : r = 0 := by omega
        exact absurd (Subtype.ext (Matrix.ext fun a b ↦ by
          fin_cases a; fin_cases b; simpa [Matrix.trace] using LinearMap.mem_ker.mp v.2)) hv0
    have _ : IsKilling ℂ (sl (Fin (r + 1)) ℂ) := inferInstance
    ext h
    have hlie2 : ⁅(h : sl (Fin (r + 1)) ℂ), v⁆ =
        ∑ q, (B.repr v q * TauCeti.specialLinearRootBasisWeight q h) • B q := by
      conv_lhs => rw [← B.sum_repr v]
      rw [lie_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [B]; rw [lie_smul, ← LieSubalgebra.coe_bracket_of_module,
        TauCeti.lie_specialLinearDiagonalCartan_specialLinearRootBasis, smul_smul]
    have hcoeff := congrArg (fun x ↦ B.repr x p)
      ((IsKilling.lie_eq_smul_of_mem_rootSpace hv_mem h).symm.trans hlie2)
    simp only [map_smul, map_sum, Finsupp.smul_apply, Finset.sum_apply', smul_eq_mul,
      B.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hcoeff
    rw [mul_comm] at hcoeff; exact (mul_left_cancel₀ hp hcoeff.symm).symm
  rcases p with i | q
  · exact False.elim <| hα <| by
      change (α : TauCeti.specialLinearDiagonalCartan r ℂ → ℂ) = 0
      rw [hw_eq, TauCeti.specialLinearRootBasisWeight_inl]; rfl
  · refine ⟨q, Weight.ext (fun h ↦ by rw [hw_eq, TauCeti.specialLinearRootBasisWeight_inr]; rfl),
      fun q' hq' ↦ ?_⟩
    have hweq : TauCeti.specialLinearEpsilon r ℂ q.1.1 - TauCeti.specialLinearEpsilon r ℂ q.1.2 =
        TauCeti.specialLinearEpsilon r ℂ q'.1.1 - TauCeti.specialLinearEpsilon r ℂ q'.1.2 :=
      DFunLike.coe_injective (by
        rw [← TauCeti.specialLinearRootBasisWeight_inr q, ← hw_eq, hq']; rfl)
    have hev := congrArg (fun f : Module.Dual ℂ _ ↦
      f ⟨singleSubSingle q.1.1 q.1.2 1, mem_slDiagCartan_singleSubSingle r q.1.1 q.1.2⟩) hweq
    simp only [LinearMap.sub_apply, TauCeti.specialLinearEpsilon_apply, val_singleSubSingle,
      Matrix.sub_apply, diag_single_apply, q.2, q.2.symm, eq_self, ↓reduceIte] at hev
    apply Subtype.ext; apply Prod.ext <;>
      (split_ifs at hev; all_goals first | (norm_num at hev; done) | simp_all)

private lemma slRootWeight_ne {r : ℕ} {a b c d : Fin (r + 1)} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : (a, b) ≠ (c, d)) : slRootWeight r hab ≠ slRootWeight r hcd := fun heq ↦
  have ⟨_, _, hu⟩ := sl_weight_pair_existsUnique r _ (slRootWeight_isNonZero r hab)
  hne (congrArg Subtype.val ((hu ⟨(a, b), hab⟩ rfl).trans (hu ⟨(c, d), hcd⟩ heq).symm))

private noncomputable def slE0 (r : ℕ)
    (α : Weight ℂ (TauCeti.specialLinearDiagonalCartan r ℂ) (sl (Fin (r + 1)) ℂ)) :
    sl (Fin (r + 1)) ℂ :=
  if hα : α.IsNonZero then
    let p := (sl_weight_pair_existsUnique r α hα).choose; single p.1.1 p.1.2 p.2 (1 : ℂ)
  else 0

private lemma slE0_slRootWeight (r : ℕ) {i j : Fin (r + 1)} (hij : i ≠ j) :
    slE0 r (slRootWeight r hij) = single i j hij (1 : ℂ) := by
  have hα := slRootWeight_isNonZero r hij; simp only [slE0, dite_eq_left hα]
  have hp : (sl_weight_pair_existsUnique r (slRootWeight r hij) hα).choose = ⟨(i, j), hij⟩ :=
    ((sl_weight_pair_existsUnique r (slRootWeight r hij) hα).choose_spec.2 ⟨(i, j), hij⟩ rfl).symm
  set q := (sl_weight_pair_existsUnique r (slRootWeight r hij) hα).choose
  ext a b; change (single q.1.1 q.1.2 q.2 (1 : ℂ)).1 a b = (single i j hij (1 : ℂ)).1 a b; rw [hp]

private lemma slE0_isSl2System (r : ℕ) (hr : 1 ≤ r) : TauCeti.IsSl2System (slE0 r) := by
  have _ : IsSimple ℂ (sl (Fin (r + 1)) ℂ) :=
    LieAlgebra.SpecialLinear.isSimple_sl (by simp; omega)
  have _ : IsKilling ℂ (sl (Fin (r + 1)) ℂ) := inferInstance
  refine ⟨fun α ↦ ?_, fun α hα ↦ ?_, fun α hα ↦ ?_⟩
  · by_cases hnz : α.IsNonZero
    · obtain ⟨⟨⟨i, j⟩, hij⟩, hα_root, _⟩ := sl_weight_pair_existsUnique r α hnz
      rw [hα_root, slE0_slRootWeight]; exact single_mem_rootSpace_diagonal r hij
    · simp only [slE0, dite_eq_right hnz]; exact Submodule.zero_mem _
  · obtain ⟨⟨⟨i, j⟩, hij⟩, hα_root, _⟩ := sl_weight_pair_existsUnique r α hα
    rw [hα_root, neg_slRootWeight, slE0_slRootWeight, slE0_slRootWeight,
      TauCeti.lie_single_single_eq_singleSubSingle hij (1 : ℂ)]
    have hm_neg := single_mem_rootSpace_diagonal r hij.symm
    change _ ∈ rootSpace _ (slRootWeight r hij.symm : _ → ℂ) at hm_neg
    rw [← neg_slRootWeight r hij] at hm_neg
    exact (TauCeti.isSl2Triple_single (R := ℂ) hij).h_eq_coroot
      (H := TauCeti.specialLinearDiagonalCartan r ℂ) (slRootWeight_isNonZero r hij)
      (single_mem_rootSpace_diagonal r hij) hm_neg
  · simp [slE0, show ¬ α.IsNonZero from fun h ↦ h hα]

private lemma slE0_isChevalleySystem (r : ℕ) (hr : 1 ≤ r) :
    TauCeti.IsChevalleySystem (slNegTranspose (Fin (r + 1))) (slE0 r) := by
  refine ⟨slE0_isSl2System r hr, fun α ↦ ?_⟩
  by_cases hα : α.IsNonZero
  · obtain ⟨⟨⟨i, j⟩, hij⟩, hα_root, _⟩ := sl_weight_pair_existsUnique r α hα
    rw [hα_root, neg_slRootWeight, slE0_slRootWeight, slE0_slRootWeight]
    ext a b; rw [coe_slNegTranspose, Matrix.neg_apply, Matrix.transpose_apply]
    change -(Matrix.single i j (1 : ℂ) b a) = -(Matrix.single j i (1 : ℂ) a b)
    simp [Matrix.single_apply, and_comm]
  · simp only [slE0, dite_eq_right hα,
      dite_eq_right (fun h ↦ hα (LieModule.Weight.isNonZero_neg.mp h)), map_zero, neg_zero]

private lemma reflectionPerm_slRootWeight_eq (r : ℕ) {a b c d : Fin (r + 1)}
    (hab : a ≠ b) (hcd : c ≠ d) {e f : Fin (r + 1)} (hef : e ≠ f)
    (hcalc : ∀ h : TauCeti.specialLinearDiagonalCartan r ℂ,
      TauCeti.specialLinearEpsilon r ℂ c h - TauCeti.specialLinearEpsilon r ℂ d h -
        ((if c = a then (1 : ℂ) else 0) - (if c = b then 1 else 0) -
          ((if d = a then 1 else 0) - (if d = b then 1 else 0))) *
          (TauCeti.specialLinearEpsilon r ℂ a h - TauCeti.specialLinearEpsilon r ℂ b h) =
        TauCeti.specialLinearEpsilon r ℂ e h - TauCeti.specialLinearEpsilon r ℂ f h) :
    ∀ [IsKilling ℂ (sl (Fin (r + 1)) ℂ)],
      ((IsKilling.rootSystem (TauCeti.specialLinearDiagonalCartan r ℂ)).reflectionPerm
        (slRoot r hab) (slRoot r hcd) :
        Weight ℂ (TauCeti.specialLinearDiagonalCartan r ℂ) (sl (Fin (r + 1)) ℂ)) =
        slRootWeight r hef := by
  intro _; let H := TauCeti.specialLinearDiagonalCartan r ℂ
  let α := slRoot r hab; let β := slRoot r hcd; ext h
  have hm_neg := single_mem_rootSpace_diagonal r hab.symm
  change _ ∈ rootSpace H (slRootWeight r hab.symm : H → ℂ) at hm_neg
  rw [← neg_slRootWeight r hab] at hm_neg
  have hcor : (IsKilling.coroot (L := sl (Fin (r + 1)) ℂ) α.1 : sl (Fin (r + 1)) ℂ) =
      singleSubSingle a b (1 : ℂ) :=
    ((TauCeti.isSl2Triple_single (R := ℂ) hab).h_eq_coroot (H.isNonZero_coe_root α)
      (single_mem_rootSpace_diagonal r hab) hm_neg).symm
  have hrr := (IsKilling.rootSystem H).root_reflectionPerm α β
  rw [IsKilling.rootSystem_root_apply, IsKilling.rootSystem_root_apply] at hrr
  have href := (congrArg DFunLike.coe hrr).trans
    (TauCeti.coe_rootSystem_reflection_apply α (β.1 : Module.Dual ℂ H))
  change (⇑(((IsKilling.rootSystem H).reflectionPerm α β).1 : Module.Dual ℂ H)) h = _
  rw [congrFun href h]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Weight.toLinear_apply, α, β, slRoot]
  have hcor' : ((IsKilling.coroot (L := sl (Fin (r + 1)) ℂ) (slRootWeight r hab) :
      sl (Fin (r + 1)) ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) =
      (singleSubSingle a b (1 : ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :=
    congrArg Subtype.val hcor
  simp only [slRootWeight_apply, TauCeti.specialLinearEpsilon_apply, hcor', val_singleSubSingle,
    Matrix.sub_apply, diag_single_apply]
  simpa only [TauCeti.specialLinearEpsilon_apply] using hcalc h

/-- **Counterexample to Corollary 2.5(ii) for root-vector scalings (`main.tex` lines 532–534)**:
on `g = sl (Fin 3) ℂ` (`IsSimple ℂ g`) with Cartan `H = TauCeti.specialLinearDiagonalCartan 2 ℂ`,
rescaling `(0, 2)` by `2` and `(2, 0)` by `2⁻¹` yields a genuine `TauCeti.IsSl2System E`, yet the
simple reflection `s₀₁` does not extend to a Lie homomorphism sending `E α` to `E (s₀₁ α)`. -/
theorem errata_cor2_5_ii_sl2System_counterexample :
    let g := SpecialLinear.sl (Fin 3) ℂ
    let H := TauCeti.specialLinearDiagonalCartan 2 ℂ
    IsSimple ℂ g ∧
      ∀ [IsSimple ℂ g] [IsKilling ℂ g] (α₀₁ : H.root),
        (α₀₁.1 : H → ℂ) =
          TauCeti.specialLinearEpsilon 2 ℂ 0 - TauCeti.specialLinearEpsilon 2 ℂ 1 →
        let s₀₁ := (IsKilling.rootSystem H).reflectionPerm α₀₁
        ∃ E : Weight ℂ H g → g, TauCeti.IsSl2System E ∧
          ¬ ∃ τ : g →ₗ⁅ℂ⁆ g, ∀ α : H.root, τ (E α.1) = E (s₀₁ α).1 := by
  classical
  intro g H; refine ⟨LieAlgebra.SpecialLinear.isSimple_sl (by simp), ?_⟩
  intro _ _ α₀₁ hα₀₁ s₀₁
  obtain rfl : α₀₁ = slRoot 2 (by decide : (0 : Fin 3) ≠ 1) :=
    Subtype.ext (Weight.ext (congrFun hα₀₁))
  let r02 := slRootWeight 2 (by decide : (0 : Fin 3) ≠ 2)
  let r20 := slRootWeight 2 (by decide : (2 : Fin 3) ≠ 0)
  let u : Weight ℂ H g → ℂ := fun α ↦ if α = r02 then 2 else if α = r20 then 2⁻¹ else 1
  let E : Weight ℂ H g → g := fun α ↦ u α • slE0 2 α
  have hu : ∀ α : Weight ℂ H g, α.IsNonZero → u α * u (-α) = 1 := fun α _ ↦ by
    have hne : r02 ≠ r20 := slRootWeight_ne (by decide) (by decide) (by decide)
    have h02 : -r02 = r20 := neg_slRootWeight 2 _; have h20 : -r20 = r02 := neg_slRootWeight 2 _
    dsimp [u]; rcases eq_or_ne α r02 with rfl | h1; · simp [h02, hne.symm]
    rcases eq_or_ne α r20 with rfl | h2; · simp [h20, hne.symm]
    have hn1 : -α ≠ r02 := fun h ↦ h2 (by rw [← neg_neg α, h, h02])
    have hn2 : -α ≠ r20 := fun h ↦ h1 (by rw [← neg_neg α, h, h20])
    simp [h1, h2, hn1, hn2]
  refine ⟨E, (slE0_isSl2System 2 (by omega)).smul u hu, fun ⟨τ, hτ⟩ ↦ ?_⟩
  let r01 := slRoot 2 (by decide : (0 : Fin 3) ≠ 1)
  let α₁₂ := slRoot 2 (by decide : (1 : Fin 3) ≠ 2)
  let α₀₂ := slRoot 2 (by decide : (0 : Fin 3) ≠ 2)
  have hs01 : (s₀₁ r01 : Weight ℂ H g) = slRootWeight 2 (by decide : (1 : Fin 3) ≠ 0) :=
    reflectionPerm_slRootWeight_eq 2 (by decide) (by decide) (by decide) fun _ ↦ by simp; ring
  have hs12 : (s₀₁ α₁₂ : Weight ℂ H g) = α₀₂.1 :=
    reflectionPerm_slRootWeight_eq 2 (by decide) (by decide) (by decide) fun _ ↦ by simp
  have hs02 : (s₀₁ α₀₂ : Weight ℂ H g) = α₁₂.1 :=
    reflectionPerm_slRootWeight_eq 2 (by decide) (by decide) (by decide) fun _ ↦ by simp
  have hE1 : ∀ (a b : Fin 3) (hab : a ≠ b), (a, b) ≠ (0, 2) ∧ (a, b) ≠ (2, 0) →
      E (slRootWeight 2 hab) = single a b hab (1 : ℂ) := fun a b hab h ↦ by
    simp [E, u, r02, r20, slRootWeight_ne hab _ h.1, slRootWeight_ne hab _ h.2, slE0_slRootWeight]
  have hE01 : E r01.1 = single 0 1 (by decide) (1 : ℂ) := hE1 0 1 (by decide) (by decide)
  have hE12 : E α₁₂.1 = single 1 2 (by decide) (1 : ℂ) := hE1 1 2 (by decide) (by decide)
  have hE10 := hE1 1 0 (by decide) (by decide)
  have hE02 : E α₀₂.1 = (2 : ℂ) • single 0 2 (by decide) (1 : ℂ) := by
    simp [E, u, r02, α₀₂, slRoot, slE0_slRootWeight]
  have hLHS : τ ⁅E r01.1, E α₁₂.1⁆ = (2⁻¹ : ℂ) • single 1 2 (by decide) (1 : ℂ) := by
    have hbr : ⁅E r01.1, E α₁₂.1⁆ = (2⁻¹ : ℂ) • E α₀₂.1 := by
      rw [hE01, hE12, hE02, lie_single_single_of_ne (by decide) (by decide) (by decide),
        smul_smul]; norm_num
    rw [hbr, map_smul, hτ α₀₂, hs02]; exact congrArg ((2⁻¹ : ℂ) • ·) hE12
  have hRHS : τ ⁅E r01.1, E α₁₂.1⁆ = (2 : ℂ) • single 1 2 (by decide) (1 : ℂ) := by
    rw [τ.map_lie, hτ r01, hs01, hE10, hτ α₁₂, hs12, hE02, lie_smul,
      lie_single_single_of_ne (by decide) (by decide) (by decide)]
  have hmat := congrArg (fun X : g ↦ (X : Matrix (Fin 3) (Fin 3) ℂ) 1 2) (hLHS.symm.trans hRHS)
  simp at hmat; norm_num at hmat

/-- **Counterexample to Corollary 2.5(ii) for Chevalley systems (`main.tex` lines 532–534)**:
on `g = sl (Fin 4) ℂ` (`IsSimple ℂ g`) with Cartan `H = TauCeti.specialLinearDiagonalCartan 3 ℂ`
and Chevalley involution `ω(X) = -Xᵀ`, negating the `±(ε₀ - ε₂)` root vectors gives a genuine
`TauCeti.IsChevalleySystem ω E'`, yet `s₂₃` fails to extend to a Lie homomorphism. -/
theorem errata_cor2_5_ii_chevalley_counterexample :
    let g := SpecialLinear.sl (Fin 4) ℂ; let H := TauCeti.specialLinearDiagonalCartan 3 ℂ
    IsSimple ℂ g ∧ ∃ ω : g ≃ₗ⁅ℂ⁆ g,
      (∀ X : g, (ω X : Matrix (Fin 4) (Fin 4) ℂ) = -(X : Matrix (Fin 4) (Fin 4) ℂ)ᵀ) ∧
      ∀ [IsSimple ℂ g] [IsKilling ℂ g] (α₂₃ : H.root),
        (α₂₃.1 : H → ℂ) =
          TauCeti.specialLinearEpsilon 3 ℂ 2 - TauCeti.specialLinearEpsilon 3 ℂ 3 →
        let s₂₃ := (IsKilling.rootSystem H).reflectionPerm α₂₃
        ∃ E' : Weight ℂ H g → g, TauCeti.IsChevalleySystem ω E' ∧
          ¬ ∃ τ : g →ₗ⁅ℂ⁆ g, ∀ α : H.root, τ (E' α.1) = E' (s₂₃ α).1 := by
  classical
  intro g H
  refine ⟨LieAlgebra.SpecialLinear.isSimple_sl (by simp), slNegTranspose (Fin 4),
    coe_slNegTranspose, ?_⟩
  intro _ _ α₂₃ hα₂₃ s₂₃
  obtain rfl : α₂₃ = slRoot 3 (by decide : (2 : Fin 4) ≠ 3) :=
    Subtype.ext (Weight.ext (congrFun hα₂₃))
  let r02 := slRootWeight 3 (by decide : (0 : Fin 4) ≠ 2)
  let r20 := slRootWeight 3 (by decide : (2 : Fin 4) ≠ 0)
  let u' : Weight ℂ H g → ℂ := fun α ↦ if α = r02 ∨ α = r20 then -1 else 1
  let E' : Weight ℂ H g → g := fun α ↦ u' α • slE0 3 α
  have hu_neg : ∀ α : Weight ℂ H g, α.IsNonZero → u' (-α) = u' α := fun α _ ↦ by
    have hiff : (-α = r02 ∨ -α = r20) ↔ (α = r02 ∨ α = r20) := by
      rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_slRootWeight, neg_slRootWeight, or_comm]
    simp only [u', hiff]
  refine ⟨E', (slE0_isChevalleySystem 3 (by omega)).smul u'
    (fun α hα ↦ by rw [hu_neg α hα]; dsimp [u']; split_ifs <;> norm_num) hu_neg, fun ⟨τ, hτ⟩ ↦ ?_⟩
  let α₀₁ := slRoot 3 (by decide : (0 : Fin 4) ≠ 1)
  let α₁₂ := slRoot 3 (by decide : (1 : Fin 4) ≠ 2)
  let α₀₂ := slRoot 3 (by decide : (0 : Fin 4) ≠ 2)
  let α₁₃ := slRoot 3 (by decide : (1 : Fin 4) ≠ 3)
  let α₀₃ := slRoot 3 (by decide : (0 : Fin 4) ≠ 3)
  have hE1 : ∀ (a b : Fin 4) (hab : a ≠ b), (a, b) ≠ (0, 2) ∧ (a, b) ≠ (2, 0) →
      E' (slRootWeight 3 hab) = single a b hab (1 : ℂ) := fun a b hab h ↦ by
    simp [E', u', r02, r20, slRootWeight_ne hab _ h.1, slRootWeight_ne hab _ h.2,
      slE0_slRootWeight]
  have hE01 : E' α₀₁.1 = single 0 1 (by decide) (1 : ℂ) := hE1 0 1 (by decide) (by decide)
  have hE12 : E' α₁₂.1 = single 1 2 (by decide) (1 : ℂ) := hE1 1 2 (by decide) (by decide)
  have hE13 : E' α₁₃.1 = single 1 3 (by decide) (1 : ℂ) := hE1 1 3 (by decide) (by decide)
  have hE03 : E' α₀₃.1 = single 0 3 (by decide) (1 : ℂ) := hE1 0 3 (by decide) (by decide)
  have hE02 : E' α₀₂.1 = -single 0 2 (by decide) (1 : ℂ) := by
    simp [E', u', r02, α₀₂, slRoot, slE0_slRootWeight]
  have hs01 : (s₂₃ α₀₁ : Weight ℂ H g) = α₀₁.1 :=
    reflectionPerm_slRootWeight_eq 3 (by decide) (by decide) (by decide) fun _ ↦ by simp
  have hs12 : (s₂₃ α₁₂ : Weight ℂ H g) = α₁₃.1 :=
    reflectionPerm_slRootWeight_eq 3 (by decide) (by decide) (by decide) fun _ ↦ by simp
  have hs02 : (s₂₃ α₀₂ : Weight ℂ H g) = α₀₃.1 :=
    reflectionPerm_slRootWeight_eq 3 (by decide) (by decide) (by decide) fun _ ↦ by simp
  have hLHS : τ ⁅E' α₀₁.1, E' α₁₂.1⁆ = -single 0 3 (by decide) (1 : ℂ) := by
    have hbr : ⁅E' α₀₁.1, E' α₁₂.1⁆ = -E' α₀₂.1 := by
      rw [hE01, hE12, hE02, neg_neg, lie_single_single_of_ne (by decide) (by decide) (by decide)]
    rw [hbr, map_neg, hτ α₀₂, hs02]; exact congrArg Neg.neg hE03
  have hRHS : τ ⁅E' α₀₁.1, E' α₁₂.1⁆ = single 0 3 (by decide) (1 : ℂ) := by
    rw [τ.map_lie, hτ α₀₁, hs01, hE01, hτ α₁₂, hs12, hE13,
      lie_single_single_of_ne (by decide) (by decide) (by decide)]
  have hmat := congrArg (fun X : g ↦ (X : Matrix (Fin 4) (Fin 4) ℂ) 0 3) (hLHS.symm.trans hRHS)
  simp at hmat; norm_num at hmat

/-- **Counterexample to Corollary 2.5(ii) on `sl (Fin 2) ℂ`**:
Chevalley's Weyl reflection automorphism `TauCeti.weylAut` sends `e₀ = sl2StandardBasis ℂ 1` to
`-f₀ = -(sl2StandardBasis ℂ 2)` rather than `+f₀ = sl2StandardBasis ℂ 2`. -/
theorem errata_cor2_5_ii_weylAut_sign :
    let g := SpecialLinear.sl (Fin 2) ℂ; let _ : LieAlgebra ℚ g := TauCeti.ratLieAlgebra ℂ g
    let t := isSl2Triple_sl2StandardBasis ℂ
    ∀ (he : ∀ y : g, ∃ k, ((LieAlgebra.ad ℂ g (sl2StandardBasis ℂ 1)) ^ k) y = 0)
      (hf : ∀ y : g, ∃ k, ((LieAlgebra.ad ℂ g (sl2StandardBasis ℂ 2)) ^ k) y = 0),
      TauCeti.weylAut t he hf (sl2StandardBasis ℂ 1) = -(sl2StandardBasis ℂ 2) ∧
        TauCeti.weylAut t he hf (sl2StandardBasis ℂ 1) ≠ sl2StandardBasis ℂ 2 := by
  intro g _ t he hf
  have hweyl : TauCeti.weylAut t he hf (sl2StandardBasis ℂ 1) = -(sl2StandardBasis ℂ 2) :=
    TauCeti.weylAut_apply_e he hf t
  refine ⟨hweyl, fun hpos ↦ ?_⟩
  have hm := congrArg (fun X : g ↦ (X : Matrix (Fin 2) (Fin 2) ℂ) 1 0) (hweyl.symm.trans hpos)
  simp [sl2StandardBasis_two, val_single] at hm; norm_num at hm

end Cor2_5_ii

/-! ### 4. Section 5 Erratum: Theorem 5.1 (`z₀²` vs `z₀` degree discrepancy) -/

section Thm5_1

open LieAlgebra.SpecialLinear

private lemma sl_ad_diag_mem_eigenspace {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (B : Module.Basis (Fin 3) ℂ L) (hb1 : ⁅B 0, B 1⁆ = (2 : ℂ) • B 1)
    (hb2 : ⁅B 0, B 2⁆ = -((2 : ℂ) • B 2)) (μ : ℂ) (x : L) :
    x ∈ (LieAlgebra.ad ℂ L (B 0)).eigenspace μ ↔
      μ * B.repr x 0 = 0 ∧ (μ - 2) * B.repr x 1 = 0 ∧ (μ + 2) * B.repr x 2 = 0 := by
  rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply]
  have hx : x = B.repr x 0 • B 0 + B.repr x 1 • B 1 + B.repr x 2 • B 2 := by
    conv_lhs => rw [← B.sum_repr x, Fin.sum_univ_three]
  have hbr : ⁅B 0, x⁆ = (2 * B.repr x 1) • B 1 + (-2 * B.repr x 2) • B 2 := by
    conv_lhs => rw [hx]
    rw [lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_self, smul_zero, zero_add, hb1, hb2,
      smul_smul, smul_neg, smul_smul, ← neg_smul]; congr 2 <;> ring
  have hsm : μ • x =
      (μ * B.repr x 0) • B 0 + (μ * B.repr x 1) • B 1 + (μ * B.repr x 2) • B 2 := by
    conv_lhs => rw [hx]; simp only [smul_add, smul_smul]
  constructor
  · intro h; have hdiff := (hbr.symm.trans h).trans hsm
    have h0 := congrArg (B.repr · 0) hdiff; have h1 := congrArg (B.repr · 1) hdiff
    have h2 := congrArg (B.repr · 2) hdiff
    simp only [map_add, map_smul, B.repr_self, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, mul_one,
      mul_zero, add_zero, zero_add] at h0 h1 h2
    exact ⟨by linear_combination -h0, by linear_combination -h1, by linear_combination -h2⟩
  · rintro ⟨h0, h1, h2⟩; rw [hbr, hsm,
      show μ * B.repr x 1 = 2 * B.repr x 1 from by linear_combination h1,
      show μ * B.repr x 2 = -2 * B.repr x 2 from by linear_combination h2, h0, zero_smul,
      zero_add]

/-- **Counterexample to Theorem 5.1 Eq. (5.1) (`main.tex` line 737)**:
for `L = sl (Fin 2) ℂ` (`finrank ℂ L = 3`) in the adjoint representation, `(k₀, k₁, k₂, k₃) =
(1, 0, 1, 0)`, yet Eq. (5.1) has degree `4 ≠ 3 = (def2_1_charPoly L L B).totalDegree`. -/
theorem errata_thm5_1_counterexample :
    let L := SpecialLinear.sl (Fin 2) ℂ
    let B := sl2StandardBasis ℂ
    let k : ℕ → ℕ := fun i ↦ if i = 0 then 1 else if i = 2 then 1 else 0
    let paperPoly : MvPolynomial (Option (Fin 3)) ℂ :=
      ∏ i ∈ Finset.range 4, (MvPolynomial.X none ^ 2 - MvPolynomial.C ((i : ℂ) ^ 2) *
        (MvPolynomial.X (some 0) ^ 2 +
          MvPolynomial.X (some 1) * MvPolynomial.X (some 2))) ^ k i
    IsSimple ℂ L ∧
      Module.finrank ℂ L = 3 ∧
      k 0 = Module.finrank ℂ ((LieAlgebra.ad ℂ L (B 0)).eigenspace 0) ∧
      (∀ i ∈ Finset.Icc 1 3,
        k i = Module.finrank ℂ ((LieAlgebra.ad ℂ L (B 0)).eigenspace (i : ℂ))) ∧
      Module.finrank ℂ L = k 0 + 2 * (k 1 + k 2 + k 3) ∧
      paperPoly.totalDegree = 4 ∧
      (def2_1_charPoly L L B).totalDegree = 3 ∧
      def2_1_charPoly L L B ≠ paperPoly := by
  intro L B k paperPoly
  have hfin : Module.finrank ℂ L = 3 := by rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  have heig := sl_ad_diag_mem_eigenspace B (lie_sl2StandardBasis_zero_one ℂ)
    (lie_sl2StandardBasis_zero_two ℂ)
  have hk0 : Module.finrank ℂ ((LieAlgebra.ad ℂ L (B 0)).eigenspace 0) = 1 := by
    suffices h : (LieAlgebra.ad ℂ L (B 0)).eigenspace 0 = Submodule.span ℂ {B 0} from
      h ▸ finrank_span_singleton (B.ne_zero 0)
    ext x; rw [heig, Submodule.mem_span_singleton]
    refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨B.repr x 0, ?_⟩, fun ⟨c, hx⟩ ↦ by subst hx; simp [B.repr_self]⟩
    rw [← B.sum_repr x, Fin.sum_univ_three, (mul_eq_zero.mp h1).resolve_left (by norm_num),
      (mul_eq_zero.mp h2).resolve_left (by norm_num)]; simp
  have hk2 : Module.finrank ℂ ((LieAlgebra.ad ℂ L (B 0)).eigenspace 2) = 1 := by
    suffices h : (LieAlgebra.ad ℂ L (B 0)).eigenspace 2 = Submodule.span ℂ {B 1} from
      h ▸ finrank_span_singleton (B.ne_zero 1)
    ext x; rw [heig, Submodule.mem_span_singleton]
    refine ⟨fun ⟨h0, _, h2⟩ ↦ ⟨B.repr x 1, ?_⟩, fun ⟨c, hx⟩ ↦ by subst hx; simp [B.repr_self]⟩
    rw [← B.sum_repr x, Fin.sum_univ_three, (mul_eq_zero.mp h0).resolve_left (by norm_num),
      (mul_eq_zero.mp h2).resolve_left (by norm_num)]; simp
  have hk_bot : ∀ m : ℕ, m ≠ 0 → m ≠ 2 →
      Module.finrank ℂ ((LieAlgebra.ad ℂ L (B 0)).eigenspace (m : ℂ)) = 0 := fun m hm0 hm2 ↦ by
    suffices hbot : (LieAlgebra.ad ℂ L (B 0)).eigenspace (m : ℂ) = ⊥ by rw [hbot, finrank_bot]
    ext x; rw [heig, Submodule.mem_bot]
    refine ⟨fun ⟨h0, h1, h2⟩ ↦ ?_, fun hx ↦ by subst hx; simp⟩
    have hm2' : (m : ℂ) - 2 ≠ 0 := fun h ↦ hm2 (by exact_mod_cast sub_eq_zero.mp h)
    have hmp2' : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (m : ℝ) + 2).ne'
    rw [← B.sum_repr x, Fin.sum_univ_three,
      (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hm0),
      (mul_eq_zero.mp h1).resolve_left hm2', (mul_eq_zero.mp h2).resolve_left hmp2']; simp
  have hpaper : paperPoly = MvPolynomial.X none ^ 2 * MvPolynomial.sl2QuadPoly (4 : ℂ) := by
    dsimp [paperPoly]
    rw [show Finset.range 4 = {0, 1, 2, 3} from by decide, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [k, ↓reduceIte, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero,
      show (3 = 0) ↔ False from by decide, show (3 = 2) ↔ False from by decide, pow_zero,
      pow_one, mul_one, Nat.cast_zero, zero_pow two_ne_zero, map_zero, zero_mul, sub_zero,
      MvPolynomial.sl2QuadPoly_def]; norm_num
  have hdeg_char : (def2_1_charPoly L L B).totalDegree = 3 := by
    rw [(def2_1_isHomogeneous_charPoly L L B).totalDegree (def2_1_charPoly_ne_zero L L B), hfin]
  have hdeg_paper : paperPoly.totalDegree = 4 :=
    (hpaper ▸ (MvPolynomial.isHomogeneous_X_pow (R := ℂ) none 2).mul
      (MvPolynomial.isHomogeneous_sl2QuadPoly (4 : ℂ))).totalDegree fun h0 ↦ by
      have hev := congrArg (MvPolynomial.eval (Option.elim' (1 : ℂ) 0)) h0
      rw [hpaper] at hev; simp [MvPolynomial.sl2QuadPoly_def] at hev
  refine ⟨isSimple_sl_fin_two ℂ, hfin, hk0.symm, fun i hi ↦ ?_, by simp [hfin, k],
    hdeg_paper, hdeg_char, fun heq ↦ by have h := congrArg MvPolynomial.totalDegree heq; omega⟩
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩; interval_cases i
  · rw [hk_bot 1 (by omega) (by omega)]; simp [k]
  · simpa [k] using hk2.symm
  · rw [hk_bot 3 (by omega) (by omega)]; simp [k]

/-- **Companion embedding counterexample to Theorem 5.1 Eq. (5.1) (`main.tex` line 737)**:
on `L = sl (Fin 2) ℂ` with diagonal Cartan `H = TauCeti.slTwoDiagonalCartan ℂ` and simple root
`α = TauCeti.slTwoRootIndex ℂ`, `(sl2StandardBasis ℂ 0, sl2StandardBasis ℂ 1,
sl2StandardBasis ℂ 2)` has `sl2StandardBasis ℂ 0 = coroot α`, `sl2StandardBasis ℂ 1 ∈ L_α`,
`sl2StandardBasis ℂ 2 ∈ L_{-α}`, and induces `φ = ht.toLieHom ℂ = LieHom.id`, yet
`def2_1_charPoly L L B ≠ paperPoly`. -/
theorem errata_thm5_1_embedding_counterexample :
    let L := SpecialLinear.sl (Fin 2) ℂ
    let H := TauCeti.slTwoDiagonalCartan ℂ
    let α : H.root := TauCeti.slTwoRootIndex ℂ
    let B := sl2StandardBasis ℂ
    let k : ℕ → ℕ := fun i ↦ if i = 0 then 1 else if i = 2 then 1 else 0
    let paperPoly : MvPolynomial (Option (Fin 3)) ℂ :=
      ∏ i ∈ Finset.range 4, (MvPolynomial.X none ^ 2 - MvPolynomial.C ((i : ℂ) ^ 2) *
        (MvPolynomial.X (some 0) ^ 2 +
          MvPolynomial.X (some 1) * MvPolynomial.X (some 2))) ^ k i
    IsSimple ℂ L ∧
      B 0 = (IsKilling.coroot (α : Weight ℂ H L)).1 ∧
      ∃ ht : IsSl2Triple (IsKilling.coroot (α : Weight ℂ H L)).1 (B 1) (B 2),
        B 1 ∈ rootSpace H (α.1 : H → ℂ) ∧
        B 2 ∈ rootSpace H ((-α.1 : Weight ℂ H L) : H → ℂ) ∧
        let φ := ht.toLieHom ℂ
        Function.Injective φ ∧ φ = LieHom.id ∧ def2_1_charPoly L L B ≠ paperPoly := by
  intro L H α B k paperPoly
  have h0 : B 0 = (IsKilling.coroot (α : Weight ℂ H L)).1 := by
    dsimp only [B, α, H, L]; rw [TauCeti.coe_slTwoRootIndex, TauCeti.coroot_slTwoRoot,
      TauCeti.coe_slTwoCartanGenerator, sl2StandardBasis_zero]
  have ht : IsSl2Triple (IsKilling.coroot (α : Weight ℂ H L)).1 (B 1) (B 2) :=
    h0 ▸ isSl2Triple_sl2StandardBasis ℂ
  have he : B 1 ∈ rootSpace H (α.1 : H → ℂ) := by
    dsimp only [B, α, H, L]; rw [sl2StandardBasis_one, TauCeti.coe_slTwoRootIndex]
    exact TauCeti.single_zero_one_mem_rootSpace_slTwoRoot 1
  have hf : B 2 ∈ rootSpace H ((-α.1 : Weight ℂ H L) : H → ℂ) := by
    have hneg : ((-α.1 : Weight ℂ H L) : H → ℂ) = -(TauCeti.slTwoRoot ℂ : H → ℂ) := by
      ext x; change -(α.1 : H → ℂ) x = -(TauCeti.slTwoRoot ℂ : H → ℂ) x
      rw [TauCeti.coe_slTwoRootIndex]
    rw [sl2StandardBasis_two, hneg]; exact TauCeti.single_one_zero_mem_rootSpace_neg_slTwoRoot 1
  have hφ_id : ht.toLieHom ℂ = LieHom.id := by
    have hlin : (ht.toLieHom ℂ : L →ₗ[ℂ] L) = LinearMap.id := by
      refine B.ext fun i ↦ ?_; fin_cases i
      · exact (ht.toLieHom_sl2StandardBasis_zero ℂ).trans h0.symm
      · exact ht.toLieHom_sl2StandardBasis_one ℂ
      · exact ht.toLieHom_sl2StandardBasis_two ℂ
    exact LieHom.ext fun x ↦ LinearMap.congr_fun hlin x
  exact ⟨isSimple_sl_fin_two ℂ, h0, ht, he, hf, ht.toLieHom_injective ℂ, hφ_id,
    errata_thm5_1_counterexample.2.2.2.2.2.2.2⟩

end Thm5_1

/-! ### 5. Section 5 Errata: Theorem 5.4 and Table 1 Multiplicities -/

section Thm5_4_Table1

open TauCeti.DynkinType LieAlgebra.SpecialLinear

private lemma isSimple_of_lieEquiv {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (e : L ≃ₗ⁅K⁆ L') [hL' : IsSimple K L'] : IsSimple K L := by
  have hna : ¬ IsLieAbelian L := fun hL ↦ hL'.non_abelian (e.surjective.isLieAbelian hL)
  rw [← LieAlgebra.isSimple_iff_of_not_isLieAbelian K L hna]
  have hex : ∃ y : L', y ≠ 0 := by
    by_contra h0; push Not at h0; exact hL'.non_abelian ⟨fun a b ↦ by rw [h0 a, h0 b, lie_zero]⟩
  let _ : Nontrivial (LieIdeal K L) := ⟨⟨⊥, ⊤, fun h ↦ by
    obtain ⟨y, hy0⟩ := hex; exact hy0 (by simpa using congrArg e ((LieSubmodule.mem_bot _).mp
      (h ▸ trivial : e.symm y ∈ (⊥ : LieIdeal K L))))⟩⟩
  refine ⟨fun I ↦ or_iff_not_imp_left.mpr fun hI_ne ↦ ?_⟩
  let J : LieIdeal K L' :=
    { toSubmodule := (I : Submodule K L).map e.toLinearMap
      lie_mem := fun {z} _ ⟨x, hx, hxz⟩ ↦ ⟨⁅e.symm z, x⁆, I.lie_mem hx, by
        rw [← hxz]; change e ⁅e.symm z, x⁆ = ⁅z, e x⁆; rw [e.map_lie, e.apply_symm_apply]⟩ }
  rcases hL'.eq_bot_or_eq_top J with hJ | hJ
  · exfalso; apply hI_ne; rw [← LieSubmodule.toSubmodule_inj]
    exact eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot _).mpr <| e.injective <|
      ((LieSubmodule.mem_bot _).mp (hJ ▸ ⟨x, hx, rfl⟩ : e x ∈ (⊥ : LieIdeal K L'))).trans
        (map_zero e).symm
  · rw [← LieSubmodule.toSubmodule_inj]; refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨x', hx', hxx'⟩ := (hJ ▸ trivial : e x ∈ (J : Submodule K L'))
    exact e.injective hxx' ▸ hx'

private lemma dynkin_coroot_eigenspace_finrank (t : TauCeti.DynkinType) (ht : t.Valid)
    (L₀ : Type*) [LieRing L₀] [LieAlgebra ℂ L₀] [FiniteDimensional ℂ L₀]
    [IsKilling ℂ L₀] (H : LieSubalgebra ℂ L₀) [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℂ H L₀]
    (eRS : (t.rootSystemBaseChange ht ℂ).Equiv (IsKilling.rootSystem H))
    (hrank : Module.finrank ℂ H = t.rank) (α : Fin t.numRoots) (h₀ : L₀)
    (hh_eq : h₀ = (IsKilling.coroot (L := L₀) (eRS.indexEquiv α).1 : L₀)) (m : ℤ) :
    Module.finrank ℂ ((LieAlgebra.ad ℂ L₀ h₀).eigenspace (m : ℂ)) =
      (if m = 0 then t.rank else 0) + t.pairingMult ht α m := by
  classical
  let α' := eRS.indexEquiv α
  have hint := TauCeti.isInternal_rootSpace (K := ℂ) (H := H) (L := L₀)
  have heig_eq : (LieAlgebra.ad ℂ L₀ h₀).eigenspace (m : ℂ) =
      (⨆ (w : Weight ℂ H L₀) (_ : w (IsKilling.coroot (L := L₀) α'.1) = (m : ℂ)),
        (rootSpace H (w : H → ℂ)).toSubmodule) := by
    refine le_antisymm ?_ (iSup₂_le fun w hwm x hx ↦ by
      rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply, hh_eq,
        ← LieSubalgebra.coe_bracket_of_module, IsKilling.lie_eq_smul_of_mem_rootSpace hx, hwm])
    intro x hx; rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply, hh_eq] at hx
    obtain ⟨xd, hxd⟩ := hint.2 x
    have hx_sum : x = ∑ w ∈ xd.support, (xd w : L₀) := by
      rw [← hxd]; conv_lhs => rw [← DirectSum.sum_support_of xd]
      simp only [map_sum, DirectSum.coeAddMonoidHom_of]
    have hbr_sum : ⁅(IsKilling.coroot (L := L₀) α'.1 : L₀), x⁆ =
        ∑ w ∈ xd.support, (w (IsKilling.coroot (L := L₀) α'.1)) • (xd w : L₀) := by
      rw [hx_sum, lie_sum]; exact Finset.sum_congr rfl fun w _ ↦ by
        rw [← LieSubalgebra.coe_bracket_of_module]
        exact IsKilling.lie_eq_smul_of_mem_rootSpace (xd w).2 _
    have h0 : ∑ w ∈ xd.support,
        ((w (IsKilling.coroot (L := L₀) α'.1) - (m : ℂ)) • (xd w : L₀)) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hbr_sum, ← Finset.smul_sum, ← hx_sum]
      exact sub_eq_zero.mpr hx
    let gsum : DirectSum (Weight ℂ H L₀) (fun w ↦ (rootSpace H (w : H → ℂ)).toSubmodule) :=
      ∑ u ∈ xd.support, DirectSum.of _ u
        ⟨(u (IsKilling.coroot (L := L₀) α'.1) - (m : ℂ)) • (xd u : L₀),
          Submodule.smul_mem _ _ (xd u).2⟩
    have hg_zero : gsum = 0 :=
      hint.1 (by simpa [gsum, map_sum, DirectSum.coeAddMonoidHom_of] using h0)
    rw [hx_sum]; refine Submodule.sum_mem _ fun w hw ↦ ?_
    by_cases hwm : w (IsKilling.coroot (L := L₀) α'.1) = (m : ℂ)
    · exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hwm (xd w).2)
    · have hw0 := congrArg (fun d : DirectSum (Weight ℂ H L₀) _ ↦ (d w : L₀)) hg_zero
      dsimp [gsum] at hw0
      rw [DirectSum.sum_apply, Finset.sum_eq_single w, DirectSum.of_eq_same] at hw0
      · rw [(smul_eq_zero.mp (by simpa using hw0 : (w (IsKilling.coroot (L := L₀) α'.1) -
          (m : ℂ)) • (xd w : L₀) = 0)).resolve_left (sub_ne_zero.mpr hwm)]
        exact Submodule.zero_mem _
      · intro u _ huw; rw [DirectSum.of_eq_of_ne _ _ _ huw.symm]
      · intro hnot; exact (hnot hw).elim
  rw [heig_eq]
  let S := {w : Weight ℂ H L₀ // w (IsKilling.coroot (L := L₀) α'.1) = (m : ℂ)}
  rw [show (⨆ (w : Weight ℂ H L₀) (_ : w (IsKilling.coroot (L := L₀) α'.1) = (m : ℂ)),
        (rootSpace H (w : H → ℂ)).toSubmodule) =
      ⨆ w : S, (rootSpace H (w.1 : H → ℂ)).toSubmodule by simp [S, iSup_subtype],
    TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep
      (V := fun w : S ↦ (rootSpace H (w.1 : H → ℂ)).toSubmodule)
      (hint.submodule_iSupIndep.comp Subtype.val_injective)]
  have hpair : ∀ β : H.root,
      ((β : Weight ℂ H L₀) (IsKilling.coroot (L := L₀) α'.1) = (m : ℂ)) ↔
        (t.rationalRootSystem ht).pairingIn ℤ (eRS.indexEquiv.symm β) α = m := fun β ↦ by
    have hp := eRS.toHom.pairing (i := eRS.indexEquiv.symm β) (j := α)
    simp only [Equiv.apply_symm_apply] at hp
    rw [(IsKilling.rootSystem_pairing_apply (H := H) α' β).symm, hp,
      TauCeti.pairing_rootPairingBaseChange, ← (t.rationalRootSystem ht).algebraMap_pairingIn ℤ]
    simp [algebraMap_int_eq]
  let S_nz := {β : H.root // (t.rationalRootSystem ht).pairingIn ℤ (eRS.indexEquiv.symm β) α = m}
  have hcard_nz : Fintype.card S_nz = t.pairingMult ht α m := by
    let eS : S_nz ≃ {j : Fin t.numRoots // (t.rationalRootSystem ht).pairingIn ℤ j α = m} :=
      { toFun := fun β ↦ ⟨eRS.indexEquiv.symm β.1, β.2⟩
        invFun := fun j ↦ ⟨eRS.indexEquiv j.1, by simpa using j.2⟩
        left_inv := fun β ↦ Subtype.ext (eRS.indexEquiv.apply_symm_apply β.1)
        right_inv := fun j ↦ Subtype.ext (eRS.indexEquiv.symm_apply_apply j.1) }
    rw [Fintype.card_congr eS, Fintype.card_subtype, pairingMult_def]
  have hfin_nz : ∀ β : S_nz, Module.finrank ℂ (rootSpace H (β.1.1 : H → ℂ)) = 1 :=
    fun β ↦ IsKilling.finrank_rootSpace_eq_one β.1.1 (H.isNonZero_coe_root β.1)
  have hzero_ne_bot : genWeightSpace L₀ (0 : H → ℂ) ≠ ⊥ := fun hbot ↦ by
    have hm : (IsKilling.coroot (L := L₀) α'.1 : L₀) ∈ genWeightSpace L₀ (0 : H → ℂ) :=
      LieAlgebra.toLieSubmodule_le_rootSpace_zero ℂ L₀ H (IsKilling.coroot (L := L₀) α'.1).2
    rw [hbot] at hm; refine (fun h0 ↦ ?_) ((LieSubmodule.mem_bot _).mp hm)
    have hp := IsKilling.rootSystem_pairing_apply (H := H) α' α'
    rw [RootPairing.pairing_same, show IsKilling.coroot (L := L₀) α'.1 = 0 from Subtype.ext h0,
      map_zero] at hp; norm_num at hp
  let w0 : Weight ℂ H L₀ := ⟨0, hzero_ne_bot⟩
  have hw0_eq : ∀ w : Weight ℂ H L₀, w.IsZero → w = w0 := fun _ hw ↦ Weight.ext (fun h ↦ by
    change (_ : H → ℂ) h = (0 : H → ℂ) h; rw [Weight.IsZero.eq hw, Pi.zero_apply])
  by_cases hm0 : m = 0
  · subst hm0; rw [ite_eq_left rfl]
    let e0 : Unit ⊕ S_nz ≃ S :=
      { toFun := Sum.elim (fun _ ↦ ⟨w0, by simp [show (w0 : H → ℂ) = 0 from rfl]⟩)
          (fun β ↦ ⟨β.1.1, (hpair β.1).mpr β.2⟩)
        invFun := fun w ↦ if hw : w.1.IsZero then Sum.inl ()
          else Sum.inr ⟨⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩,
            (hpair ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩).mp w.2⟩
        left_inv := fun x ↦ by
          rcases x with ⟨⟩ | ⟨β, _⟩; · simp [Weight.IsZero, show (w0 : H → ℂ) = 0 from rfl]
          · simp [H.isNonZero_coe_root β]
        right_inv := fun ⟨w, hw⟩ ↦ by
          by_cases hwz : w.IsZero
          · exact Subtype.ext (by simp [hwz, (hw0_eq w hwz).symm])
          · simp [hwz] }
    rw [← Equiv.sum_comp e0]; simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    change Module.finrank ℂ (rootSpace H (w0 : H → ℂ)) +
        ∑ β : S_nz, Module.finrank ℂ (rootSpace H (β.1.1 : H → ℂ)) = t.rank + t.pairingMult ht α 0
    rw [show (w0 : H → ℂ) = 0 from rfl, TauCeti.finrank_rootSpace_zero_eq_finrank_cartan, hrank]
    simp only [hfin_nz, Finset.sum_const, Finset.card_univ, hcard_nz, smul_eq_mul, mul_one]
  · rw [ite_eq_right hm0, zero_add]
    let e_nz : S_nz ≃ S :=
      { toFun := fun β ↦ ⟨β.1.1, (hpair β.1).mpr β.2⟩
        invFun := fun w ↦ ⟨⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hwz ↦ hm0
          (Int.cast_injective (by
            have h0 : (w.1 : Weight ℂ H L₀) (IsKilling.coroot (L := L₀) α'.1) = 0 := by
              rw [hw0_eq w.1 hwz]; simp [show (w0 : H → ℂ) = 0 from rfl]
            exact (w.2.symm.trans h0).trans Int.cast_zero.symm))⟩⟩, (hpair ⟨w.1, _⟩).mp w.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp e_nz]
    change ∑ β : S_nz, Module.finrank ℂ (rootSpace H (β.1.1 : H → ℂ)) = t.pairingMult ht α m
    simp only [hfin_nz, Finset.sum_const, Finset.card_univ, hcard_nz, smul_eq_mul, mul_one]

private lemma finrank_ad_eigenspace_eq_of_lieEquiv {K L L₀ : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing L₀] [LieAlgebra K L₀]
    (eL : L ≃ₗ⁅K⁆ L₀) (h₀ : L₀) (μ : K) :
    Module.finrank K ((LieAlgebra.ad K L (eL.symm h₀)).eigenspace μ) =
      Module.finrank K ((LieAlgebra.ad K L₀ h₀).eigenspace μ) := by
  have heig_map : ((LieAlgebra.ad K L (eL.symm h₀)).eigenspace μ).map
      eL.toLinearEquiv.toLinearMap = (LieAlgebra.ad K L₀ h₀).eigenspace μ := by
    ext y; simp only [Submodule.mem_map, Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨eL.symm y, ?_, eL.apply_symm_apply y⟩⟩
    · rw [← hxy, LinearEquiv.coe_coe, eL.coe_toLinearEquiv, ← LieEquiv.apply_symm_apply eL h₀,
        ← LieEquiv.coe_coe, ← LieHom.map_lie, LieEquiv.coe_coe, hx, ← LieEquiv.coe_coe, map_smul]
    · exact eL.injective (by simp [hy])
  rw [← heig_map]
  exact (Submodule.equivMapOfInjective eL.toLinearEquiv.toLinearMap eL.injective _).finrank_eq

private lemma dynkin_sl2_ad_charPoly_aux (t : TauCeti.DynkinType) (ht : t.Valid)
    (α : Fin t.numRoots) (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (eL : L ≃ₗ⁅ℂ⁆ RootPairing.GeckConstruction.lieAlgebra (t.baseChangeBase ht ℂ)) :
    IsSimple ℂ L ∧ Module.finrank ℂ L = t.rank + t.numRoots ∧
      ∃ (h e f : L) (ht_sl2 : IsSl2Triple h e f),
        Module.finrank ℂ ((LieAlgebra.ad ℂ L h).eigenspace 0) = t.rank + t.pairingMult ht α 0 ∧
        (∀ m : ℕ, 0 < m →
          Module.finrank ℂ ((LieAlgebra.ad ℂ L h).eigenspace (m : ℂ)) = t.pairingMult ht α m) ∧
        (∀ m : ℕ, 3 < m → (LieAlgebra.ad ℂ L h).eigenspace (m : ℂ) = ⊥) ∧
        (let _ := LieRingModule.compLieHom L (ht_sl2.toLieHom ℂ)
         let _ := LieModule.compLieHom L (ht_sl2.toLieHom ℂ)
         def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (sl2StandardBasis ℂ) =
           MvPolynomial.X none ^ (t.rank + t.pairingMult ht α 0) *
             ∏ m ∈ Finset.Icc (1 : ℕ) 3,
               MvPolynomial.sl2QuadPoly ((m : ℂ) ^ 2) ^ t.pairingMult ht α (m : ℤ)) := by
  classical
  let b := t.baseChangeBase ht ℂ; let L₀ := RootPairing.GeckConstruction.lieAlgebra b
  let H := RootPairing.GeckConstruction.cartanSubalgebra' b
  let _ : IsSimple ℂ L₀ := inferInstance; let _ : IsKilling ℂ L₀ := inferInstance
  let eRS := RootPairing.GeckConstruction.equivRootSystem b; let α' : H.root := eRS.indexEquiv α
  obtain ⟨h₀, e₀, f₀, htsl₀, he_root, hf_root⟩ :=
    IsKilling.exists_isSl2Triple_of_weight_isNonZero (H.isNonZero_coe_root α')
  have hrank : Module.finrank ℂ H = t.rank := by
    rw [Module.finrank_eq_card_basis (RootPairing.GeckConstruction.basis (K := ℂ) b).cartanBasis,
      Fintype.card_coe]; exact (t.hasCartanType_baseChange ht ℂ).card_support
  have hdim₀ : Module.finrank ℂ L₀ = t.rank + t.numRoots := by
    rw [TauCeti.finrank_eq_finrank_cartan_add_card_root (H := H), hrank,
      ← Fintype.card_coe, Fintype.card_congr eRS.indexEquiv.symm, Fintype.card_fin]
  have heig_fin := dynkin_coroot_eigenspace_finrank t ht L₀ H eRS hrank α h₀
    (htsl₀.h_eq_coroot (H.isNonZero_coe_root α') he_root hf_root)
  let h : L := eL.symm h₀; let e : L := eL.symm e₀; let f : L := eL.symm f₀
  have htsl : IsSl2Triple h e f :=
    { h_ne_zero := by simpa [h] using htsl₀.h_ne_zero
      lie_e_f := by apply eL.injective; simp [e, f, h, htsl₀.lie_e_f]
      lie_h_e_nsmul := by apply eL.injective; simp [e, h, htsl₀.lie_h_e_nsmul]
      lie_h_f_nsmul := by apply eL.injective; simp [f, h, htsl₀.lie_h_f_nsmul] }
  have hk0 : Module.finrank ℂ ((LieAlgebra.ad ℂ L h).eigenspace 0) =
      t.rank + t.pairingMult ht α 0 := by
    rw [show h = eL.symm h₀ from rfl, finrank_ad_eigenspace_eq_of_lieEquiv eL h₀ 0]
    have h0 := heig_fin 0; rwa [ite_eq_left rfl, Int.cast_zero] at h0
  have hkm : ∀ m : ℕ, 0 < m →
      Module.finrank ℂ ((LieAlgebra.ad ℂ L h).eigenspace (m : ℂ)) = t.pairingMult ht α m :=
    fun m hm ↦ by
      rw [show h = eL.symm h₀ from rfl, finrank_ad_eigenspace_eq_of_lieEquiv eL h₀ (m : ℂ)]
      have hm' := heig_fin m; rwa [ite_eq_right (by omega : (m : ℤ) ≠ 0), zero_add,
        Int.cast_natCast] at hm'
  have hbound : ∀ m : ℕ, 3 < m → (LieAlgebra.ad ℂ L h).eigenspace (m : ℂ) = ⊥ := fun m hm ↦
    Submodule.finrank_eq_zero.mp <| (hkm m (by omega)).trans <|
      t.pairingMult_eq_zero_of_notMem ht α (by simp; omega)
  refine ⟨isSimple_of_lieEquiv eL, eL.toLinearEquiv.finrank_eq.trans hdim₀,
    h, e, f, htsl, hk0, hkm, hbound, ?_⟩
  intro _ _
  have hcp := LieModule.charPoly_compLieHom_isSl2Triple_eq_of_bound (K := ℂ) (V := L)
    htsl 3 hbound
  rw [def2_1_charPoly_def, hcp, show Module.finrank ℂ
    ((LieModule.toEnd ℂ L L h).eigenspace 0) = t.rank + t.pairingMult ht α 0 from hk0]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun m hm ↦
    congrArg (MvPolynomial.sl2QuadPoly ((m : ℂ) ^ 2) ^ ·) (hkm m (Finset.mem_Icc.mp hm).1))

private lemma dynkin_sl2_ad_charPoly (t : TauCeti.DynkinType) (ht : t.Valid)
    (α : Fin t.numRoots) :
    let L := t.lieAlgebraBaseChange ht ℂ
    IsSimple ℂ L ∧ Module.finrank ℂ L = t.rank + t.numRoots ∧
      ∃ (h e f : L) (ht_sl2 : IsSl2Triple h e f),
        Module.finrank ℂ ((LieAlgebra.ad ℂ L h).eigenspace 0) = t.rank + t.pairingMult ht α 0 ∧
        (∀ m : ℕ, 0 < m →
          Module.finrank ℂ ((LieAlgebra.ad ℂ L h).eigenspace (m : ℂ)) = t.pairingMult ht α m) ∧
        (∀ m : ℕ, 3 < m → (LieAlgebra.ad ℂ L h).eigenspace (m : ℂ) = ⊥) ∧
        (let _ := LieRingModule.compLieHom L (ht_sl2.toLieHom ℂ)
         let _ := LieModule.compLieHom L (ht_sl2.toLieHom ℂ)
         def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (sl2StandardBasis ℂ) =
           MvPolynomial.X none ^ (t.rank + t.pairingMult ht α 0) *
             ∏ m ∈ Finset.Icc (1 : ℕ) 3,
               MvPolynomial.sl2QuadPoly ((m : ℂ) ^ 2) ^ t.pairingMult ht α (m : ℤ)) := by
  let _ : LieRing (Matrix ((t.baseChangeBase ht ℂ).support ⊕ Fin t.numRoots)
      ((t.baseChangeBase ht ℂ).support ⊕ Fin t.numRoots) ℂ) := LieRing.ofAssociativeRing
  exact dynkin_sl2_ad_charPoly_aux t ht α _
    (LieEquiv.ofEq _ _ (congrArg SetLike.coe (t.lieAlgebraBaseChange_def ht ℂ)))

private lemma dynkin_row_ne (t : TauCeti.DynkinType) (ht : t.Valid) (α : Fin t.numRoots)
    {d k₀ a₀ k₁ k₂ k₃ : ℕ} {P Q : Prop} (hd : t.rank + t.numRoots = d) (hk₀ : t.rank + a₀ = k₀)
    (hm : t.pairingMult ht α 0 = a₀ ∧ t.pairingMult ht α 1 = k₁ ∧
      t.pairingMult ht α 2 = k₂ ∧ t.pairingMult ht α 3 = k₃) (hp : P) (hq : Q) :
    IsSimple ℂ (t.lieAlgebraBaseChange ht ℂ) ∧
      Module.finrank ℂ (t.lieAlgebraBaseChange ht ℂ) = d ∧
      t.rank + t.pairingMult ht α 0 = k₀ ∧ t.pairingMult ht α 1 = k₁ ∧
      t.pairingMult ht α 2 = k₂ ∧ t.pairingMult ht α 3 = k₃ ∧ P ∧ Q :=
  have h := dynkin_sl2_ad_charPoly t ht α
  ⟨h.1, h.2.1.trans hd, by rw [hm.1, hk₀], hm.2.1, hm.2.2.1, hm.2.2.2, hp, hq⟩

private lemma dynkin_fam_row (t : TauCeti.DynkinType) (ht : t.Valid) (α : Fin t.numRoots)
    {d k₀ k : ℕ} (hk : ℕ) {P : Prop} (hd : t.rank + t.numRoots = d)
    (h0 : t.rank + t.pairingMult ht α 0 = k₀) (hk_eq : k = hk) (hp : P) :
    IsSimple ℂ (t.lieAlgebraBaseChange ht ℂ) ∧
      Module.finrank ℂ (t.lieAlgebraBaseChange ht ℂ) = d ∧
      t.rank + t.pairingMult ht α 0 = k₀ ∧ k = hk ∧ P :=
  have h := dynkin_sl2_ad_charPoly t ht α; ⟨h.1, h.2.1.trans hd, h0, hk_eq, hp⟩

/-- **Counterexample to Table 1 row `Aₙ` (`main.tex` line 805)**:
true `(n² - 2n + 2, 2n - 2, 1, 0)` vs paper's `(n² - 5n + 6, 2n - 4, 1, 0)`. -/
theorem errata_table1_An_counterexample :
    (∀ (n : ℕ) (hn : 1 ≤ n) (i : Fin n),
      let ht : (A n).Valid := valid_A.mpr hn; let α := (A n).simpleIndex ht i
      (A n).rank + (A n).pairingMult ht α 0 = n ^ 2 + 2 - 2 * n ∧
        (A n).pairingMult ht α 1 = 2 * n - 2 ∧
        (A n).pairingMult ht α 2 = 1 ∧ (A n).pairingMult ht α 3 = 0) ∧
    (let ht := valid_A.mpr (by decide : 1 ≤ 3); let α := (A 3).simpleIndex ht (0 : Fin 3)
     let L := (A 3).lieAlgebraBaseChange ht ℂ
     IsSimple ℂ L ∧ Module.finrank ℂ L = 15 ∧
       (A 3).rank + (A 3).pairingMult ht α 0 = 5 ∧ (A 3).pairingMult ht α 1 = 4 ∧
       (5, 4, 1, 0) ≠ (3 ^ 2 - 5 * 3 + 6, 2 * 3 - 4, 1, 0) ∧
       ((3 : ℤ) ^ 2 - 5 * 3 + 6 + 2 * ((2 * 3 - 4) + 1 + 0) ≠ 15) ∧ ((2 * (1 : ℤ) - 4) < 0)) :=
  ⟨fun n hn i ↦ by
    have ⟨h0, h1, h2, h3⟩ := pairingMult_A (valid_A.mpr hn) i; dsimp only
    rw [h0, h1, h2, h3, rank_A]
    have : 3 * n ≤ n ^ 2 + 2 := by rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | _ <;> nlinarith
    exact ⟨by omega, rfl, rfl, rfl⟩,
   have ht := valid_A.mpr (by decide : 1 ≤ 3)
   have ⟨h0, h1, _, _⟩ := pairingMult_A ht (0 : Fin 3)
   dynkin_fam_row (A 3) ht _ 4 (by rw [rank_A, numRoots_A])
     ((congrArg (_ + ·) h0).trans (by rw [rank_A]; decide)) h1 (by decide)⟩

/-- **Counterexample to Table 1 row `Bₙ` long (`main.tex` line 807)**:
true `(2n² - 7n + 10, 4n - 6, 1, 0)` vs paper's `(2n² - 7n + 14, 4n - 8, 1, 0)`. -/
theorem errata_table1_Bn_long_counterexample :
    (∀ (n : ℕ) (hn : 2 ≤ n) (i : Fin n) (hi : (B n).IsLongSimpleRoot i),
      let ht : (B n).Valid := valid_B.mpr hn; let α := (B n).simpleIndex ht i
      (B n).rank + (B n).pairingMult ht α 0 = 2 * n ^ 2 + 10 - 7 * n ∧
        (B n).pairingMult ht α 1 = 4 * n - 6 ∧
        (B n).pairingMult ht α 2 = 1 ∧ (B n).pairingMult ht α 3 = 0) ∧
    (let ht := valid_B.mpr (by decide : 2 ≤ 3); let α := (B 3).simpleIndex ht (0 : Fin 3)
     let L := (B 3).lieAlgebraBaseChange ht ℂ
     IsSimple ℂ L ∧ Module.finrank ℂ L = 21 ∧
       (B 3).rank + (B 3).pairingMult ht α 0 = 7 ∧ (B 3).pairingMult ht α 1 = 6 ∧
       (7, 6, 1, 0) ≠ (2 * 3 ^ 2 - 7 * 3 + 14, 4 * 3 - 8, 1, 0)) :=
  ⟨fun n hn i hi ↦ by
    have ⟨h0, h1, h2, h3⟩ := pairingMult_B_long (valid_B.mpr hn) hi; dsimp only
    rw [h0, h1, h2, h3, rank_B]; have : 8 * n ≤ 2 * n ^ 2 + 10 := by nlinarith
    exact ⟨by omega, rfl, rfl, rfl⟩,
   have ht := valid_B.mpr (by decide : 2 ≤ 3)
   have ⟨h0, h1, _, _⟩ := pairingMult_B_long ht (i := (0 : Fin 3)) (by simp [isLongSimpleRoot_B])
   dynkin_fam_row (B 3) ht _ 6 (by rw [rank_B, numRoots_B]; decide)
     ((congrArg (_ + ·) h0).trans (by rw [rank_B]; decide)) h1 (by decide)⟩

/-- **Counterexample to Table 1 row `Bₙ` short (`main.tex` line 809)**:
true `(2n² - 3n + 2, 0, 2n - 1, 0)` vs paper's `(2n² - 3n - 2, 0, 2n + 1, 0)`. -/
theorem errata_table1_Bn_short_counterexample :
    (∀ (n : ℕ) (hn : 2 ≤ n) (i : Fin n) (hi : ¬ (B n).IsLongSimpleRoot i),
      let ht : (B n).Valid := valid_B.mpr hn; let α := (B n).simpleIndex ht i
      (B n).rank + (B n).pairingMult ht α 0 = 2 * n ^ 2 + 2 - 3 * n ∧
        (B n).pairingMult ht α 1 = 0 ∧
        (B n).pairingMult ht α 2 = 2 * n - 1 ∧ (B n).pairingMult ht α 3 = 0) ∧
    (let ht := valid_B.mpr (by decide : 2 ≤ 3); let α := (B 3).simpleIndex ht (2 : Fin 3)
     let L := (B 3).lieAlgebraBaseChange ht ℂ
     IsSimple ℂ L ∧ Module.finrank ℂ L = 21 ∧
       (B 3).rank + (B 3).pairingMult ht α 0 = 11 ∧ (B 3).pairingMult ht α 2 = 5 ∧
       (11, 0, 5, 0) ≠ (2 * 3 ^ 2 - 3 * 3 - 2, 0, 2 * 3 + 1, 0)) :=
  ⟨fun n hn i hi ↦ by
    have ⟨h0, h1, h2, h3⟩ := pairingMult_B_short (valid_B.mpr hn) hi; dsimp only
    rw [h0, h1, h2, h3, rank_B]; have : 4 * n ≤ 2 * n ^ 2 + 2 := by nlinarith
    exact ⟨by omega, rfl, rfl, rfl⟩,
   have ht := valid_B.mpr (by decide : 2 ≤ 3)
   have ⟨h0, _, h2, _⟩ := pairingMult_B_short ht (i := (2 : Fin 3)) (by simp [isLongSimpleRoot_B])
   dynkin_fam_row (B 3) ht _ 5 (by rw [rank_B, numRoots_B]; decide)
     ((congrArg (_ + ·) h0).trans (by rw [rank_B]; decide)) h2 (by decide)⟩

private def table1RowNe (t : TauCeti.DynkinType) (ht : t.Valid)
    (k₀ k₁ k₂ k₃ pk₀ pk₁ pk₂ pk₃ : ℕ) : Prop :=
  let L := t.lieAlgebraBaseChange ht ℂ
  ∃ (h e f : L) (ht_sl2 : IsSl2Triple h e f), Function.Injective (ht_sl2.toLieHom ℂ) ∧
    Module.finrank ℂ ((LieAlgebra.ad ℂ L h).eigenspace 0) = k₀ ∧
    Module.finrank ℂ ((LieAlgebra.ad ℂ L h).eigenspace 1) = k₁ ∧
    Module.finrank ℂ ((LieAlgebra.ad ℂ L h).eigenspace 2) = k₂ ∧
    Module.finrank ℂ ((LieAlgebra.ad ℂ L h).eigenspace 3) = k₃ ∧
    (let _ := LieRingModule.compLieHom L (ht_sl2.toLieHom ℂ)
     let _ := LieModule.compLieHom L (ht_sl2.toLieHom ℂ)
     def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (sl2StandardBasis ℂ) ≠
       MvPolynomial.X none ^ pk₀ * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ pk₁ *
         MvPolynomial.sl2QuadPoly (4 : ℂ) ^ pk₂ * MvPolynomial.sl2QuadPoly (9 : ℂ) ^ pk₃)

private lemma t1Ne (t : TauCeti.DynkinType) (ht : t.Valid) {α : Fin t.numRoots}
    {r a₀ k₀ k₁ k₂ k₃ pk₀ pk₁ pk₂ pk₃ : ℕ} (hr : t.rank = r)
    (hm : t.pairingMult ht α 0 = a₀ ∧ t.pairingMult ht α 1 = k₁ ∧
      t.pairingMult ht α 2 = k₂ ∧ t.pairingMult ht α 3 = k₃) (hk₀ : r + a₀ = k₀)
    (hne : (4 : ℂ) ^ k₀ * 15 ^ k₁ * 12 ^ k₂ * 7 ^ k₃ ≠
      (4 : ℂ) ^ pk₀ * 15 ^ pk₁ * 12 ^ pk₂ * 7 ^ pk₃) :
    table1RowNe t ht k₀ k₁ k₂ k₃ pk₀ pk₁ pk₂ pk₃ := by
  obtain ⟨_, _, h, e, f, htsl, hk0_eig, hm_eig, _, hchar⟩ := dynkin_sl2_ad_charPoly t ht α
  have h0' : t.rank + t.pairingMult ht α 0 = k₀ := by rw [hr, hm.1, hk₀]
  have hm1 : Module.finrank ℂ ((LieAlgebra.ad ℂ (t.lieAlgebraBaseChange ht ℂ) h).eigenspace 1) =
      k₁ := by rw [← Nat.cast_one]; exact (hm_eig 1 (by omega)).trans hm.2.1
  have hm2 : Module.finrank ℂ ((LieAlgebra.ad ℂ (t.lieAlgebraBaseChange ht ℂ) h).eigenspace 2) =
      k₂ := by rw [← Nat.cast_ofNat]; exact (hm_eig 2 (by omega)).trans hm.2.2.1
  have hm3 : Module.finrank ℂ ((LieAlgebra.ad ℂ (t.lieAlgebraBaseChange ht ℂ) h).eigenspace 3) =
      k₃ := by rw [← Nat.cast_ofNat]; exact (hm_eig 3 (by omega)).trans hm.2.2.2
  refine ⟨h, e, f, htsl, htsl.toLieHom_injective ℂ, hk0_eig.trans h0', hm1, hm2, hm3, ?_⟩
  intro _ _ heq
  let z : Option (Fin 3) → ℂ := fun x ↦ match x with | none => 4 | some 0 => 1 | some _ => 0
  have hev := congrArg (MvPolynomial.eval z) heq
  rw [hchar, show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} from by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hev
  simp only [Nat.cast_one, Nat.cast_ofNat, h0', hm.2.1, hm.2.2.1, hm.2.2.2, map_mul, map_pow,
    MvPolynomial.eval_X, MvPolynomial.sl2QuadPoly_def, map_sub, map_add, MvPolynomial.eval_C,
    z] at hev
  norm_num at hev; exact hne (by simpa only [mul_assoc] using hev)

private abbrev t1R := table1RowNe

private lemma table1_charPoly_ne_part1 :
    t1R (A 3) (valid_A.mpr (by decide : 1 ≤ 3)) 5 4 1 0 0 2 1 0 ∧
    t1R (B 3) (valid_B.mpr (by decide : 2 ≤ 3)) 7 6 1 0 11 4 1 0 ∧
    t1R (B 3) (valid_B.mpr (by decide : 2 ≤ 3)) 11 0 5 0 7 0 7 0 ∧
    t1R (C 3) (valid_C.mpr (by decide : 3 ≤ 3)) 11 4 1 0 15 2 1 0 ∧
    t1R G2 valid_G2 4 4 1 0 2 4 1 0 ∧ t1R G2 valid_G2 4 2 1 2 2 2 1 2 :=
  ⟨t1Ne (A 3) _ (by rw [rank_A]) (pairingMult_A _ 0) (by decide) (by norm_num),
   t1Ne (B 3) _ (by rw [rank_B]) (pairingMult_B_long _ (i := 0) (by simp [isLongSimpleRoot_B]))
     (by decide) (by norm_num),
   t1Ne (B 3) _ (by rw [rank_B]) (pairingMult_B_short _ (i := 2) (by simp [isLongSimpleRoot_B]))
     (by decide) (by norm_num),
   t1Ne (C 3) _ (by rw [rank_C]) (pairingMult_C_long _ (i := 2) (by simp [isLongSimpleRoot_C]))
     (by decide) (by norm_num),
   t1Ne G2 valid_G2 (by rw [rank_G2])
     (pairingMult_G2_long valid_G2 (i := 1) (by simp [isLongSimpleRoot_G2])) rfl (by norm_num),
   t1Ne G2 valid_G2 (by rw [rank_G2])
     (pairingMult_G2_short valid_G2 (i := 0) (by simp [isLongSimpleRoot_G2])) rfl (by norm_num)⟩

private lemma table1_charPoly_ne_part2 :
    t1R F4 valid_F4 22 14 1 0 18 14 1 0 ∧ t1R F4 valid_F4 22 8 7 0 18 14 1 0 ∧
    t1R E6 valid_E6 36 20 1 0 30 12 9 0 ∧ t1R E7 valid_E7 67 32 1 0 60 16 17 0 ∧
    t1R E8 valid_E8 134 56 1 0 126 24 33 0 :=
  ⟨t1Ne F4 valid_F4 (by rw [rank_F4])
     (pairingMult_F4_long valid_F4 (i := 0) (by simp [isLongSimpleRoot_F4])) rfl (by norm_num),
   t1Ne F4 valid_F4 (by rw [rank_F4])
     (pairingMult_F4_short valid_F4 (i := 2) (by simp [isLongSimpleRoot_F4])) rfl (by norm_num),
   t1Ne E6 valid_E6 (by rw [rank_E6]) (pairingMult_E6 valid_E6 0) rfl (by norm_num),
   t1Ne E7 valid_E7 (by rw [rank_E7]) (pairingMult_E7 valid_E7 0) rfl (by norm_num),
   t1Ne E8 valid_E8 (by rw [rank_E8]) (pairingMult_E8 valid_E8 0) rfl (by norm_num)⟩

/-- **Counterexample to Theorem 5.4 (`main.tex` lines 773, 787) and Table 1 row `Cₙ` long
(`main.tex` line 811)**: true `(2n² - 3n + 2, 2n - 2, 1, 0)` vs paper's `(15, 2, 1, 0)` and
proof `(12, 2, 1, 0)` at `n = 3`, plus polynomial inequality against Eq. (5.2). -/
theorem errata_thm5_4_table1_Cn_long_counterexample :
    (∀ (n : ℕ) (hn : 3 ≤ n) (i : Fin n) (hi : (C n).IsLongSimpleRoot i),
      let ht : (C n).Valid := valid_C.mpr hn; let α := (C n).simpleIndex ht i
      (C n).rank + (C n).pairingMult ht α 0 = 2 * n ^ 2 + 2 - 3 * n ∧
        (C n).pairingMult ht α 1 = 2 * n - 2 ∧
        (C n).pairingMult ht α 2 = 1 ∧ (C n).pairingMult ht α 3 = 0) ∧
    (let ht := valid_C.mpr (by decide : 3 ≤ 3); let α := (C 3).simpleIndex ht (2 : Fin 3)
     let L := (C 3).lieAlgebraBaseChange ht ℂ
     IsSimple ℂ L ∧ Module.finrank ℂ L = 21 ∧
       (C 3).rank + (C 3).pairingMult ht α 0 = 11 ∧ (C 3).pairingMult ht α 1 = 4 ∧
       (11, 4, 1, 0) ≠ (2 * 3 ^ 2 - 3 * 3 + 6, 2 * 3 - 4, 1, 0) ∧
       (11, 4, 1, 0) ≠ (2 * 3 ^ 2 - 4 * 3 + 6, 2 * 3 - 4, 1, 0) ∧
       ∃ (h e f : L) (ht_sl2 : IsSl2Triple h e f),
         let _ := LieRingModule.compLieHom L (ht_sl2.toLieHom ℂ)
         let _ := LieModule.compLieHom L (ht_sl2.toLieHom ℂ)
         let paperPoly : MvPolynomial (Option (Fin 3)) ℂ :=
           MvPolynomial.X none ^ (2 * 3 ^ 2 - 3 * 3 + 6) *
             MvPolynomial.sl2QuadPoly (1 : ℂ) ^ (2 * 3 - 4) * MvPolynomial.sl2QuadPoly (4 : ℂ)
         def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (sl2StandardBasis ℂ) ≠ paperPoly) := by
  refine ⟨fun n hn i hi ↦ ?_, ?_⟩
  · have ⟨h0, h1, h2, h3⟩ := pairingMult_C_long (valid_C.mpr hn) hi; dsimp only
    rw [h0, h1, h2, h3, rank_C]; have : 4 * n ≤ 2 * n ^ 2 + 2 := by nlinarith
    exact ⟨by omega, rfl, rfl, rfl⟩
  · have ht := valid_C.mpr (by decide : 3 ≤ 3)
    have ⟨h0, h1, _, _⟩ := pairingMult_C_long ht (i := 2) (by simp [isLongSimpleRoot_C])
    have h := dynkin_sl2_ad_charPoly (C 3) ht ((C 3).simpleIndex ht (2 : Fin 3))
    obtain ⟨h', e, f, htsl, _, _, _, _, _, hne⟩ := table1_charPoly_ne_part1.2.2.2.1
    refine ⟨h.1, h.2.1.trans (by rw [rank_C, numRoots_C]; decide),
      (congrArg (_ + ·) h0).trans (by rw [rank_C]; decide), h1, by decide, by decide,
      h', e, f, htsl, ?_⟩
    intro _ _ paperPoly heq; apply hne
    dsimp only [paperPoly] at heq; norm_num at heq; rw [heq, pow_zero, pow_one, mul_one]

/-- **Counterexample to Theorem 5.4 proof for `Cₙ` short (`main.tex` line 791)**:
true `k₀ = 2n² - 7n + 10` (`7` at `n = 3`) vs line 791's `2n² - 8n + 10` (`4` at `n = 3`). -/
theorem errata_thm5_4_proof_Cn_short_counterexample :
    (∀ (n : ℕ) (hn : 3 ≤ n) (i : Fin n) (hi : ¬ (C n).IsLongSimpleRoot i),
      let ht : (C n).Valid := valid_C.mpr hn; let α := (C n).simpleIndex ht i
      (C n).rank + (C n).pairingMult ht α 0 = 2 * n ^ 2 + 10 - 7 * n ∧
        (C n).pairingMult ht α 1 = 4 * n - 8 ∧
        (C n).pairingMult ht α 2 = 3 ∧ (C n).pairingMult ht α 3 = 0) ∧
    (let ht := valid_C.mpr (by decide : 3 ≤ 3); let α := (C 3).simpleIndex ht (0 : Fin 3)
     let L := (C 3).lieAlgebraBaseChange ht ℂ
     IsSimple ℂ L ∧ Module.finrank ℂ L = 21 ∧
       (C 3).rank + (C 3).pairingMult ht α 0 = 7 ∧ 7 ≠ 2 * 3 ^ 2 - 8 * 3 + 10 ∧
       (2 * 3 ^ 2 - 8 * 3 + 10) + 2 * (4 + 3 + 0) ≠ 21) :=
  ⟨fun n hn i hi ↦ by
    have ⟨h0, h1, h2, h3⟩ := pairingMult_C_short (valid_C.mpr hn) hi; dsimp only
    rw [h0, h1, h2, h3, rank_C]; have : 8 * n ≤ 2 * n ^ 2 + 10 := by nlinarith
    exact ⟨by omega, rfl, rfl, rfl⟩,
   have ht := valid_C.mpr (by decide : 3 ≤ 3)
   have ⟨h0, _, _, _⟩ := pairingMult_C_short ht (i := (0 : Fin 3)) (by simp [isLongSimpleRoot_C])
   have h := dynkin_sl2_ad_charPoly (C 3) ht ((C 3).simpleIndex ht (0 : Fin 3))
   ⟨h.1, h.2.1.trans (by rw [rank_C, numRoots_C]; decide),
     (congrArg (_ + ·) h0).trans (by rw [rank_C]; decide), by decide, by decide⟩⟩

/-- **Counterexample to Table 1 row `G₂` long (`main.tex` line 817)**:
true `(4, 4, 1, 0)` (`dim = 14`) vs paper's `(2, 4, 1, 0)` (sum `12`). -/
theorem errata_table1_G2_long_counterexample :
    let ht := valid_G2; let α := G2.simpleIndex ht (1 : Fin 2)
    IsSimple ℂ (G2.lieAlgebraBaseChange ht ℂ) ∧
      Module.finrank ℂ (G2.lieAlgebraBaseChange ht ℂ) = 14 ∧
      G2.rank + G2.pairingMult ht α 0 = 4 ∧ G2.pairingMult ht α 1 = 4 ∧
      G2.pairingMult ht α 2 = 1 ∧ G2.pairingMult ht α 3 = 0 ∧
      (4, 4, 1, 0) ≠ (2, 4, 1, 0) ∧ 2 + 2 * (4 + 1 + 0) ≠ 14 :=
  dynkin_row_ne G2 valid_G2 _ (by rw [rank_G2, numRoots_G2]) (by rw [rank_G2])
    (pairingMult_G2_long valid_G2 (i := (1 : Fin 2)) (by simp [isLongSimpleRoot_G2]))
    (by decide) (by decide)

/-- **Counterexample to Table 1 row `G₂` short (`main.tex` line 819)**:
true `(4, 2, 1, 2)` (`dim = 14`) vs paper's `(2, 2, 1, 2)` (sum `12`). -/
theorem errata_table1_G2_short_counterexample :
    let ht := valid_G2; let α := G2.simpleIndex ht (0 : Fin 2)
    IsSimple ℂ (G2.lieAlgebraBaseChange ht ℂ) ∧
      Module.finrank ℂ (G2.lieAlgebraBaseChange ht ℂ) = 14 ∧
      G2.rank + G2.pairingMult ht α 0 = 4 ∧ G2.pairingMult ht α 1 = 2 ∧
      G2.pairingMult ht α 2 = 1 ∧ G2.pairingMult ht α 3 = 2 ∧
      (4, 2, 1, 2) ≠ (2, 2, 1, 2) ∧ 2 + 2 * (2 + 1 + 2) ≠ 14 :=
  dynkin_row_ne G2 valid_G2 _ (by rw [rank_G2, numRoots_G2]) (by rw [rank_G2])
    (pairingMult_G2_short valid_G2 (i := (0 : Fin 2)) (by simp [isLongSimpleRoot_G2]))
    (by decide) (by decide)

/-- **Counterexample to Table 1 row `F₄` long (`main.tex` line 821)**:
true `(22, 14, 1, 0)` (`dim = 52`) vs paper's `(18, 14, 1, 0)` (sum `48`). -/
theorem errata_table1_F4_long_counterexample :
    let ht := valid_F4; let α := F4.simpleIndex ht (0 : Fin 4)
    IsSimple ℂ (F4.lieAlgebraBaseChange ht ℂ) ∧
      Module.finrank ℂ (F4.lieAlgebraBaseChange ht ℂ) = 52 ∧
      F4.rank + F4.pairingMult ht α 0 = 22 ∧ F4.pairingMult ht α 1 = 14 ∧
      F4.pairingMult ht α 2 = 1 ∧ F4.pairingMult ht α 3 = 0 ∧
      (22, 14, 1, 0) ≠ (18, 14, 1, 0) ∧ 18 + 2 * (14 + 1 + 0) ≠ 52 :=
  dynkin_row_ne F4 valid_F4 _ (by rw [rank_F4, numRoots_F4]) (by rw [rank_F4])
    (pairingMult_F4_long valid_F4 (i := (0 : Fin 4)) (by simp [isLongSimpleRoot_F4]))
    (by decide) (by decide)

/-- **Counterexample to Table 1 row `F₄` short (`main.tex` line 823)**:
true `(22, 8, 7, 0)` (`dim = 52`) vs paper's `(18, 14, 1, 0)` (sum `48`). -/
theorem errata_table1_F4_short_counterexample :
    let ht := valid_F4; let α := F4.simpleIndex ht (2 : Fin 4)
    IsSimple ℂ (F4.lieAlgebraBaseChange ht ℂ) ∧
      Module.finrank ℂ (F4.lieAlgebraBaseChange ht ℂ) = 52 ∧
      F4.rank + F4.pairingMult ht α 0 = 22 ∧ F4.pairingMult ht α 1 = 8 ∧
      F4.pairingMult ht α 2 = 7 ∧ F4.pairingMult ht α 3 = 0 ∧
      (22, 8, 7, 0) ≠ (18, 14, 1, 0) ∧ 18 + 2 * (14 + 1 + 0) ≠ 52 :=
  dynkin_row_ne F4 valid_F4 _ (by rw [rank_F4, numRoots_F4]) (by rw [rank_F4])
    (pairingMult_F4_short valid_F4 (i := (2 : Fin 4)) (by simp [isLongSimpleRoot_F4]))
    (by decide) (by decide)

/-- **Counterexample to Table 1 row `E₆` (`main.tex` line 825)**:
true `(36, 20, 1, 0)` (`dim = 78`) vs paper's `(30, 12, 9, 0)` (sum `72`). -/
theorem errata_table1_E6_counterexample :
    let ht := valid_E6; let α := E6.simpleIndex ht (0 : Fin 6)
    IsSimple ℂ (E6.lieAlgebraBaseChange ht ℂ) ∧
      Module.finrank ℂ (E6.lieAlgebraBaseChange ht ℂ) = 78 ∧
      E6.rank + E6.pairingMult ht α 0 = 36 ∧ E6.pairingMult ht α 1 = 20 ∧
      E6.pairingMult ht α 2 = 1 ∧ E6.pairingMult ht α 3 = 0 ∧
      (36, 20, 1, 0) ≠ (30, 12, 9, 0) ∧ 30 + 2 * (12 + 9 + 0) ≠ 78 :=
  dynkin_row_ne E6 valid_E6 _ (by rw [rank_E6, numRoots_E6]) (by rw [rank_E6])
    (pairingMult_E6 valid_E6 (0 : Fin 6)) (by decide) (by decide)

/-- **Counterexample to Table 1 row `E₇` (`main.tex` line 827)**:
true `(67, 32, 1, 0)` (`dim = 133`) vs paper's `(60, 16, 17, 0)` (sum `126`). -/
theorem errata_table1_E7_counterexample :
    let ht := valid_E7; let α := E7.simpleIndex ht (0 : Fin 7)
    IsSimple ℂ (E7.lieAlgebraBaseChange ht ℂ) ∧
      Module.finrank ℂ (E7.lieAlgebraBaseChange ht ℂ) = 133 ∧
      E7.rank + E7.pairingMult ht α 0 = 67 ∧ E7.pairingMult ht α 1 = 32 ∧
      E7.pairingMult ht α 2 = 1 ∧ E7.pairingMult ht α 3 = 0 ∧
      (67, 32, 1, 0) ≠ (60, 16, 17, 0) ∧ 60 + 2 * (16 + 17 + 0) ≠ 133 :=
  dynkin_row_ne E7 valid_E7 _ (by rw [rank_E7, numRoots_E7]) (by rw [rank_E7])
    (pairingMult_E7 valid_E7 (0 : Fin 7)) (by decide) (by decide)

/-- **Counterexample to Table 1 row `E₈` (`main.tex` line 829)**:
true `(134, 56, 1, 0)` (`dim = 248`) vs paper's `(126, 24, 33, 0)` (sum `240`). -/
theorem errata_table1_E8_counterexample :
    let ht := valid_E8; let α := E8.simpleIndex ht (0 : Fin 8)
    IsSimple ℂ (E8.lieAlgebraBaseChange ht ℂ) ∧
      Module.finrank ℂ (E8.lieAlgebraBaseChange ht ℂ) = 248 ∧
      E8.rank + E8.pairingMult ht α 0 = 134 ∧ E8.pairingMult ht α 1 = 56 ∧
      E8.pairingMult ht α 2 = 1 ∧ E8.pairingMult ht α 3 = 0 ∧
      (134, 56, 1, 0) ≠ (126, 24, 33, 0) ∧ 126 + 2 * (24 + 33 + 0) ≠ 248 :=
  dynkin_row_ne E8 valid_E8 _ (by rw [rank_E8, numRoots_E8]) (by rw [rank_E8])
    (pairingMult_E8 valid_E8 (0 : Fin 8)) (by decide) (by decide)

/-- **Characteristic-polynomial counterexamples for all 11 erroneous Table 1 rows
(`main.tex` lines 805–829)**: for `A₃`, `B₃` long, `B₃` short, `C₃` long, `G₂` long, `G₂` short,
`F₄` long, `F₄` short, `E₆`, `E₇`, and `E₈`, on `L = t.lieAlgebraBaseChange ht ℂ`, the
`sl(2, ℂ)`-restricted adjoint characteristic polynomial
`def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (sl2StandardBasis ℂ)` is not equal to the
polynomial given by the paper's printed `(pk₀, pk₁, pk₂, pk₃)`. -/
theorem errata_table1_charPoly_counterexample :
    let rowNe (t : TauCeti.DynkinType) (ht : t.Valid)
        (k₀ k₁ k₂ k₃ pk₀ pk₁ pk₂ pk₃ : ℕ) : Prop :=
      let L := t.lieAlgebraBaseChange ht ℂ
      ∃ (h e f : L) (ht_sl2 : IsSl2Triple h e f), Function.Injective (ht_sl2.toLieHom ℂ) ∧
        Module.finrank ℂ ((LieAlgebra.ad ℂ L h).eigenspace 0) = k₀ ∧
        Module.finrank ℂ ((LieAlgebra.ad ℂ L h).eigenspace 1) = k₁ ∧
        Module.finrank ℂ ((LieAlgebra.ad ℂ L h).eigenspace 2) = k₂ ∧
        Module.finrank ℂ ((LieAlgebra.ad ℂ L h).eigenspace 3) = k₃ ∧
        (let _ := LieRingModule.compLieHom L (ht_sl2.toLieHom ℂ)
         let _ := LieModule.compLieHom L (ht_sl2.toLieHom ℂ)
         def2_1_charPoly (SpecialLinear.sl (Fin 2) ℂ) L (sl2StandardBasis ℂ) ≠
           MvPolynomial.X none ^ pk₀ * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ pk₁ *
             MvPolynomial.sl2QuadPoly (4 : ℂ) ^ pk₂ * MvPolynomial.sl2QuadPoly (9 : ℂ) ^ pk₃)
    rowNe (A 3) (valid_A.mpr (by decide : 1 ≤ 3)) 5 4 1 0 0 2 1 0 ∧
      rowNe (B 3) (valid_B.mpr (by decide : 2 ≤ 3)) 7 6 1 0 11 4 1 0 ∧
      rowNe (B 3) (valid_B.mpr (by decide : 2 ≤ 3)) 11 0 5 0 7 0 7 0 ∧
      rowNe (C 3) (valid_C.mpr (by decide : 3 ≤ 3)) 11 4 1 0 15 2 1 0 ∧
      rowNe G2 valid_G2 4 4 1 0 2 4 1 0 ∧ rowNe G2 valid_G2 4 2 1 2 2 2 1 2 ∧
      rowNe F4 valid_F4 22 14 1 0 18 14 1 0 ∧ rowNe F4 valid_F4 22 8 7 0 18 14 1 0 ∧
      rowNe E6 valid_E6 36 20 1 0 30 12 9 0 ∧ rowNe E7 valid_E7 67 32 1 0 60 16 17 0 ∧
      rowNe E8 valid_E8 134 56 1 0 126 24 33 0 :=
  ⟨table1_charPoly_ne_part1.1, table1_charPoly_ne_part1.2.1, table1_charPoly_ne_part1.2.2.1,
    table1_charPoly_ne_part1.2.2.2.1, table1_charPoly_ne_part1.2.2.2.2.1,
    table1_charPoly_ne_part1.2.2.2.2.2, table1_charPoly_ne_part2.1, table1_charPoly_ne_part2.2.1,
    table1_charPoly_ne_part2.2.2.1, table1_charPoly_ne_part2.2.2.2.1,
    table1_charPoly_ne_part2.2.2.2.2⟩

end Thm5_4_Table1

end Papers.arxiv_2211_00979
