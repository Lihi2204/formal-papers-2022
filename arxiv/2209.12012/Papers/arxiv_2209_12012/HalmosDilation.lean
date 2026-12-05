module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
"p-adic Magic Contractions, p-adic von Neumann Inequality and p-adic Sz.-Nagy Dilation",
arXiv:2209.12012 (v1), https://arxiv.org/abs/2209.12012. Original paper copyright (c) 2022
K. Mahesh Krishna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_2209_12012.Defs

import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# p-adic Halmos Dilation and Fixed-Point Analysis for Magic Contractions

This module formalizes the `2 × 2` p-adic Halmos unitary dilation (, lines 167–190)
and the fixed-point analysis of p-adic magic contractions (lines 192–197) in K. Mahesh Krishna,
*p-adic Magic Contractions, p-adic von Neumann Inequality and p-adic Sz.-Nagy Dilation*
(`arXiv:2209.12012v1`), proved under standard Lean axioms.

## Main declarations

- `prodBlockOp`, `prodBlockOp_def`, `prodBlockOp_apply`, `prodBlockOp_comp`, `prodBlockOp_mul`,
  `prodBlockOp_one`: `2 × 2` block continuous linear operators on `X × X`.
- `halmosDilationOfPair`, `halmosDilationOfPair_def`, `halmosDilationOfPair_apply`,
  `halmosAdjointOfPair`, `halmosAdjointOfPair_def`, `halmosAdjointOfPair_apply`,
  `fst_comp_halmosDilationOfPair_comp_inl`, `fst_comp_halmosAdjointOfPair_comp_inl`: Halmos block
  dilation and adjoint operators for a quadruple `(T, Tstar, M_T, M_Tstar)`.
- `isPadicAdjointPair_prodBlockOp`, `IsMagicDefectPair.isPadicAdjointPair_halmosDilation`,
  `IsMagicDefectPair.halmosDilation_mul_adjoint`, `IsMagicDefectPair.halmosAdjoint_mul_dilation`,
  `IsMagicDefectPair.isPadicUnitary_halmosDilation`,
  `IsMagicDefectPair.adjoint_halmosDilation_eq`: unitarity and adjoint characterization for a
  magic defect pair.
- `IsMagicContraction.halmosDilation`, `IsMagicContraction.halmosDilation_def`,
  `IsMagicContraction.halmosDilation_apply`, `IsMagicContraction.isPadicUnitary_halmosDilation`,
  `IsMagicContraction.fst_comp_halmosDilation_comp_inl`,
  `IsMagicContraction.fst_comp_adjoint_halmosDilation_comp_inl`,
  `IsMagicContraction.padic_halmos_dilation`: canonical Halmos dilation API and bundled
  Theorem 2.5 headline statement.
- `IsMagicDefectPair.padicInner_defect_self_eq_zero_of_fixed`,
  `IsMagicDefectPair.sub_adjoint_eq_defect_sq_of_fixed`,
  `IsMagicDefectPair.adjoint_eq_self_iff_defect_sq_eq_zero_of_fixed`,
  `IsMagicContraction.adjoint_apply_eq_of_fixed_of_isAnisotropic`,
  `IsMagicContraction.adjoint_apply_eq_of_fixed_of_defect_eq_zero`: fixed-point defect identities
  and repaired adjoint fixed-point theorems under anisotropy or vanishing defect.
- `isAnisotropic_fin_two_padic_three`, `exists_magicContraction_fixedPoint_adjoint_ne_padic_five`,
  `not_forall_fixedPoint_adjoint_eq_padic_five`: anisotropy witness on `Fin 2 → ℚ_[3]` and
  counterexample/refutation of Corollary 2.6 on `Fin 2 → ℚ_[5]`.

## Source correspondence & errata

- Theorem 2.5 (, lines 167–190): `halmosDilationOfPair`, `halmosAdjointOfPair`,
  `IsMagicDefectPair.isPadicUnitary_halmosDilation`, `IsMagicContraction.halmosDilation`,
  `IsMagicContraction.isPadicUnitary_halmosDilation`,
  `IsMagicContraction.fst_comp_halmosDilation_comp_inl`,
  `IsMagicContraction.fst_comp_adjoint_halmosDilation_comp_inl`,
  `IsMagicContraction.padic_halmos_dilation`.
- Corollary 2.6 (lines 192–197, isotropic spaces): on an isotropic p-adic Hilbert space,
  `padicInner K (M_T x) (M_T x) = 0` at `T x = x` need not imply `M_T x = 0`; rather
  `x - T* x = (M_T ^ 2) x` holds unconditionally, so `T* x = x` holds iff `(M_T ^ 2) x = 0` (in
  particular when `M_T x = 0` or `X` is anisotropic, as on `Fin 2 → ℚ_[3]`). On
  `Fin 2 → ℚ_[5]` (Example 2.2), using `i ∈ ℚ_[5]` with `i ^ 2 = -1`, `T = [[0, 0], [i / 2, 1]]`
  with self-adjoint defects `M_T = [[-3 / 2, i], [i, 1]]` and `M_{T*} = [[1, 0], [0, 1 / 2]]` is a
  magic contraction with `‖T‖ ≤ 1` fixing `x = (0, 1) ≠ 0`, whereas `T* x = (i / 2, 1) ≠ x`.
-/

public section

namespace Papers.arxiv_2209_12012

open NormedSpace ContinuousLinearMap

/-! ### `2 × 2` Block Operators and p-adic Halmos Dilation -/

section BlockOpSemiring

variable {K X : Type*} [Semiring K] [TopologicalSpace X] [AddCommMonoid X] [ContinuousAdd X]
  [Module K X]

/-- The `2 × 2` block continuous linear operator `[[A, B], [C, D]]` on `X × X`, mapping
`(x, y)` to `(A x + B y, C x + D y)`. -/
def prodBlockOp (A B C D : X →L[K] X) : (X × X) →L[K] (X × X) :=
  (A.comp (ContinuousLinearMap.fst K X X) + B.comp (ContinuousLinearMap.snd K X X)).prod
    (C.comp (ContinuousLinearMap.fst K X X) + D.comp (ContinuousLinearMap.snd K X X))

/-- Definitional unfolding equality for `prodBlockOp`. -/
theorem prodBlockOp_def (A B C D : X →L[K] X) :
    prodBlockOp A B C D =
      (A.comp (ContinuousLinearMap.fst K X X) + B.comp (ContinuousLinearMap.snd K X X)).prod
        (C.comp (ContinuousLinearMap.fst K X X) + D.comp (ContinuousLinearMap.snd K X X)) := by
  unfold prodBlockOp; rfl

@[simp, grind =]
theorem prodBlockOp_apply (A B C D : X →L[K] X) (p : X × X) :
    prodBlockOp A B C D p = (A p.1 + B p.2, C p.1 + D p.2) := by
  unfold prodBlockOp; rfl

/-- Composition of `2 × 2` block continuous linear operators on `X × X` follows `2 × 2` block
matrix multiplication. -/
theorem prodBlockOp_comp (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : X →L[K] X) :
    (prodBlockOp A₁ B₁ C₁ D₁).comp (prodBlockOp A₂ B₂ C₂ D₂) =
      prodBlockOp (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_ <;>
    (simp only [comp_apply, prodBlockOp_apply, map_add, add_apply]; exact add_add_add_comm _ _ _ _)

/-- Multiplication of `2 × 2` block continuous linear operators on `X × X` follows `2 × 2` block
matrix multiplication. -/
theorem prodBlockOp_mul (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : X →L[K] X) :
    prodBlockOp A₁ B₁ C₁ D₁ * prodBlockOp A₂ B₂ C₂ D₂ =
      prodBlockOp (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) :=
  prodBlockOp_comp A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂

@[simp, grind =]
theorem prodBlockOp_one :
    prodBlockOp (1 : X →L[K] X) 0 0 1 = 1 := by
  refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_ <;> simp

end BlockOpSemiring

section HalmosPairRing

variable {K X : Type*} [Ring K] [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
  [Module K X]

/-- The `2 × 2` Halmos dilation block operator `[[T, M_{T*}], [M_T, -T*]]` on `X × X` associated
with an operator quadruple `(T, Tstar, M_T, M_Tstar)`. -/
def halmosDilationOfPair (T Tstar M_T M_Tstar : X →L[K] X) : (X × X) →L[K] (X × X) :=
  prodBlockOp T M_Tstar M_T (-Tstar)

/-- Definitional unfolding equality for `halmosDilationOfPair`. -/
theorem halmosDilationOfPair_def (T Tstar M_T M_Tstar : X →L[K] X) :
    halmosDilationOfPair T Tstar M_T M_Tstar = prodBlockOp T M_Tstar M_T (-Tstar) := by
  unfold halmosDilationOfPair; rfl

@[simp, grind =]
theorem halmosDilationOfPair_apply (T Tstar M_T M_Tstar : X →L[K] X) (p : X × X) :
    halmosDilationOfPair T Tstar M_T M_Tstar p =
      (T p.1 + M_Tstar p.2, M_T p.1 - Tstar p.2) := by
  simp [halmosDilationOfPair_def, sub_eq_add_neg]

/-- The `2 × 2` Halmos adjoint/inverse block operator `[[T*, M_T], [M_{T*}, -T]]` on `X × X`
associated with an operator quadruple `(T, Tstar, M_T, M_Tstar)`. -/
def halmosAdjointOfPair (T Tstar M_T M_Tstar : X →L[K] X) : (X × X) →L[K] (X × X) :=
  prodBlockOp Tstar M_T M_Tstar (-T)

/-- Definitional unfolding equality for `halmosAdjointOfPair`. -/
theorem halmosAdjointOfPair_def (T Tstar M_T M_Tstar : X →L[K] X) :
    halmosAdjointOfPair T Tstar M_T M_Tstar = prodBlockOp Tstar M_T M_Tstar (-T) := by
  unfold halmosAdjointOfPair; rfl

@[simp, grind =]
theorem halmosAdjointOfPair_apply (T Tstar M_T M_Tstar : X →L[K] X) (p : X × X) :
    halmosAdjointOfPair T Tstar M_T M_Tstar p =
      (Tstar p.1 + M_T p.2, M_Tstar p.1 - T p.2) := by
  simp [halmosAdjointOfPair_def, sub_eq_add_neg]

/-- Compressing `halmosDilationOfPair T Tstar M_T M_Tstar` to the first summand `X` recovers `T`. -/
theorem fst_comp_halmosDilationOfPair_comp_inl (T Tstar M_T M_Tstar : X →L[K] X) :
    (ContinuousLinearMap.fst K X X).comp
      ((halmosDilationOfPair T Tstar M_T M_Tstar).comp (ContinuousLinearMap.inl K X X)) = T := by
  ext x; simp

/-- Compressing `halmosAdjointOfPair T Tstar M_T M_Tstar` to the first summand `X` recovers
`Tstar`. -/
theorem fst_comp_halmosAdjointOfPair_comp_inl (T Tstar M_T M_Tstar : X →L[K] X) :
    (ContinuousLinearMap.fst K X X).comp
      ((halmosAdjointOfPair T Tstar M_T M_Tstar).comp (ContinuousLinearMap.inl K X X)) = Tstar := by
  ext x; simp

end HalmosPairRing

section HalmosDilationPadic

variable {K X : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] [PadicInnerProductSpace K X]

/-- If `(A, A')`, `(B, B')`, `(C, C')`, and `(D, D')` are p-adic adjoint pairs on `X`, then
`prodBlockOp A B C D` and `prodBlockOp A' C' B' D'` form a p-adic adjoint pair on `X × X`. -/
theorem isPadicAdjointPair_prodBlockOp {A A' B B' C C' D D' : X →L[K] X}
    (hA : IsPadicAdjointPair A A') (hB : IsPadicAdjointPair B B')
    (hC : IsPadicAdjointPair C C') (hD : IsPadicAdjointPair D D') :
    IsPadicAdjointPair (prodBlockOp A B C D) (prodBlockOp A' C' B' D') := by
  rw [isPadicAdjointPair_iff]
  intro p q
  simp only [prodBlockOp_apply, padicInner_prod_apply,
    PadicInnerProductSpace.padicInner_add_left, PadicInnerProductSpace.padicInner_add_right,
    isPadicAdjointPair_iff.mp hA p.1 q.1, isPadicAdjointPair_iff.mp hB p.2 q.1,
    isPadicAdjointPair_iff.mp hC p.1 q.2, isPadicAdjointPair_iff.mp hD p.2 q.2]
  ring

/-- For a magic defect pair `(M_T, M_Tstar)` of `T`, `halmosDilationOfPair` and
`halmosAdjointOfPair` form a p-adic adjoint pair on `X × X`. -/
theorem IsMagicDefectPair.isPadicAdjointPair_halmosDilation {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) :
    IsPadicAdjointPair
      (halmosDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar)
      (halmosAdjointOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar) :=
  isPadicAdjointPair_prodBlockOp
    h.isPadicAdjointable.isPadicAdjointPair
    (isPadicSelfAdjoint_iff.mp h.defectStar_selfAdjoint)
    (isPadicSelfAdjoint_iff.mp h.defect_selfAdjoint)
    h.isPadicAdjointable.isPadicAdjointPair.symm.neg

/-- Right-inverse identity `U * V = 1` for the Halmos dilation and Halmos adjoint of a magic defect
pair. -/
theorem IsMagicDefectPair.halmosDilation_mul_adjoint {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) :
    halmosDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar *
      halmosAdjointOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar = 1 := by
  rw [halmosDilationOfPair_def, halmosAdjointOfPair_def, prodBlockOp_mul]
  have h11 : T * h.isPadicAdjointable.adjoint + M_Tstar * M_Tstar = 1 := by
    rw [← sq, h.defectStar_sq, add_sub_cancel]
  have h12 : T * M_T + M_Tstar * (-T) = 0 := by rw [mul_neg, h.mul_defect, add_neg_cancel]
  have h21 : M_T * h.isPadicAdjointable.adjoint + (-h.isPadicAdjointable.adjoint) * M_Tstar = 0 :=
    by rw [neg_mul, h.defect_mul_adjoint, add_neg_cancel]
  have h22 : M_T * M_T + (-h.isPadicAdjointable.adjoint) * (-T) = 1 := by
    rw [← sq, neg_mul_neg, h.defect_sq, sub_add_cancel]
  rw [h11, h12, h21, h22, prodBlockOp_one]

/-- Left-inverse identity `V * U = 1` for the Halmos adjoint and Halmos dilation of a magic defect
pair. -/
theorem IsMagicDefectPair.halmosAdjoint_mul_dilation {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) :
    halmosAdjointOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar *
      halmosDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar = 1 := by
  rw [halmosAdjointOfPair_def, halmosDilationOfPair_def, prodBlockOp_mul]
  have h11 : h.isPadicAdjointable.adjoint * T + M_T * M_T = 1 := by
    rw [← sq, h.defect_sq, add_sub_cancel]
  have h12 : h.isPadicAdjointable.adjoint * M_Tstar + M_T * (-h.isPadicAdjointable.adjoint) = 0 :=
    by rw [mul_neg, ← h.defect_mul_adjoint, add_neg_cancel]
  have h21 : M_Tstar * T + (-T) * M_T = 0 := by rw [neg_mul, h.mul_defect, add_neg_cancel]
  have h22 : M_Tstar * M_Tstar + (-T) * (-h.isPadicAdjointable.adjoint) = 1 := by
    rw [← sq, neg_mul_neg, h.defectStar_sq, sub_add_cancel]
  rw [h11, h12, h21, h22, prodBlockOp_one]

/-- **p-adic Halmos dilation** (defect-pair form): for any magic defect pair `(M_T, M_Tstar)` of
`T : X →L[K] X`, the `2 × 2` block operator `[[T, M_{T*}], [M_T, -T*]]` on `X × X` is p-adic
unitary. -/
theorem IsMagicDefectPair.isPadicUnitary_halmosDilation {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) :
    IsPadicUnitary (halmosDilationOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar) :=
  IsPadicUnitary.of_isPadicAdjointPair
    h.isPadicAdjointPair_halmosDilation
    h.halmosDilation_mul_adjoint
    h.halmosAdjoint_mul_dilation

/-- Explicit formula for the p-adic adjoint of the Halmos dilation of a magic defect pair. -/
theorem IsMagicDefectPair.adjoint_halmosDilation_eq {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) :
    h.isPadicUnitary_halmosDilation.isPadicAdjointable.adjoint =
      halmosAdjointOfPair T h.isPadicAdjointable.adjoint M_T M_Tstar :=
  h.isPadicAdjointPair_halmosDilation.adjoint_eq _

private theorem isMagicContraction_defectPair_adjoint_eq {T : X →L[K] X}
    (hT : IsMagicContraction T) :
    hT.isMagicDefectPair.isPadicAdjointable.adjoint = hT.adjoint :=
  hT.isMagicDefectPair.isPadicAdjointable.isPadicAdjointPair.unique hT.isPadicAdjointPair

/-- Chosen `2 × 2` p-adic Halmos unitary dilation on `X × X` of a magic contraction
`T : X →L[K] X`. -/
noncomputable def IsMagicContraction.halmosDilation {T : X →L[K] X}
    (hT : IsMagicContraction T) : (X × X) →L[K] (X × X) :=
  halmosDilationOfPair T hT.adjoint hT.defect hT.defectStar

/-- Definitional unfolding equality for `IsMagicContraction.halmosDilation`. -/
theorem IsMagicContraction.halmosDilation_def {T : X →L[K] X} (hT : IsMagicContraction T) :
    hT.halmosDilation = halmosDilationOfPair T hT.adjoint hT.defect hT.defectStar := by
  unfold IsMagicContraction.halmosDilation; rfl

@[simp, grind =]
theorem IsMagicContraction.halmosDilation_apply {T : X →L[K] X} (hT : IsMagicContraction T)
    (p : X × X) :
    hT.halmosDilation p =
      (T p.1 + hT.defectStar p.2, hT.defect p.1 - hT.adjoint p.2) :=
  halmosDilationOfPair_apply T hT.adjoint hT.defect hT.defectStar p

/-- **p-adic Halmos dilation**: for any p-adic magic contraction `T : X →L[K] X`, its Halmos
dilation `hT.halmosDilation` on `X × X` is p-adic unitary. -/
theorem IsMagicContraction.isPadicUnitary_halmosDilation {T : X →L[K] X}
    (hT : IsMagicContraction T) :
    IsPadicUnitary hT.halmosDilation := by
  rw [hT.halmosDilation_def, ← isMagicContraction_defectPair_adjoint_eq hT]
  exact hT.isMagicDefectPair.isPadicUnitary_halmosDilation

/-- First Halmos compression identity `T = P_X ∘ U ∘ ι_X` for a magic contraction `T`. -/
theorem IsMagicContraction.fst_comp_halmosDilation_comp_inl {T : X →L[K] X}
    (hT : IsMagicContraction T) :
    (ContinuousLinearMap.fst K X X).comp
      (hT.halmosDilation.comp (ContinuousLinearMap.inl K X X)) = T :=
  fst_comp_halmosDilationOfPair_comp_inl T hT.adjoint hT.defect hT.defectStar

/-- Adjoint Halmos compression identity `T* = P_X ∘ U* ∘ ι_X` for a magic contraction `T`. -/
theorem IsMagicContraction.fst_comp_adjoint_halmosDilation_comp_inl {T : X →L[K] X}
    (hT : IsMagicContraction T) :
    (ContinuousLinearMap.fst K X X).comp
      (hT.isPadicUnitary_halmosDilation.isPadicAdjointable.adjoint.comp
        (ContinuousLinearMap.inl K X X)) = hT.adjoint := by
  have hadj : IsPadicAdjointPair hT.halmosDilation
      (halmosAdjointOfPair T hT.adjoint hT.defect hT.defectStar) := by
    rw [hT.halmosDilation_def, ← isMagicContraction_defectPair_adjoint_eq hT]
    exact hT.isMagicDefectPair.isPadicAdjointPair_halmosDilation
  rw [hadj.adjoint_eq hT.isPadicUnitary_halmosDilation.isPadicAdjointable]
  exact fst_comp_halmosAdjointOfPair_comp_inl T hT.adjoint hT.defect hT.defectStar

end HalmosDilationPadic

/-- **p-adic Halmos dilation** (bundled headline theorem): for any p-adic magic contraction
`T : X →L[K] X` on a p-adic inner product space `X` over an ultrametric normed field `K`, the
`2 × 2` Halmos dilation `U = hT.halmosDilation` on `X × X` is p-adic unitary and satisfies
`P_X ∘ U ∘ ι_X = T` and `P_X ∘ U* ∘ ι_X = T*`. -/
theorem IsMagicContraction.padic_halmos_dilation {K X : Type*}
    [NormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [PadicInnerProductSpace K X] {T : X →L[K] X} (hT : IsMagicContraction T) :
    IsPadicUnitary hT.halmosDilation ∧
      (ContinuousLinearMap.fst K X X).comp
        (hT.halmosDilation.comp (ContinuousLinearMap.inl K X X)) = T ∧
      (ContinuousLinearMap.fst K X X).comp
        (hT.isPadicUnitary_halmosDilation.isPadicAdjointable.adjoint.comp
          (ContinuousLinearMap.inl K X X)) = hT.adjoint :=
  ⟨hT.isPadicUnitary_halmosDilation,
    hT.fst_comp_halmosDilation_comp_inl,
    hT.fst_comp_adjoint_halmosDilation_comp_inl⟩

/-! ### Fixed Points of Magic Contractions: Exact Defect Criterion and Counterexample -/

section FixedPoints

variable {K X : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] [PadicInnerProductSpace K X]

/-- If `(M_T, M_Tstar)` is a magic defect pair for `T` and `T x = x`, then `M_T x` is isotropic:
`padicInner K (M_T x) (M_T x) = 0`. -/
theorem IsMagicDefectPair.padicInner_defect_self_eq_zero_of_fixed
    {T M_T M_Tstar : X →L[K] X} (h : IsMagicDefectPair T M_T M_Tstar) {x : X} (hx : T x = x) :
    padicInner K (M_T x) (M_T x) = 0 := by
  have hself : IsPadicAdjointPair M_T M_T := isPadicSelfAdjoint_iff.mp h.defect_selfAdjoint
  calc
    padicInner K (M_T x) (M_T x) = padicInner K x ((M_T ^ 2) x) := by
      rw [(isPadicAdjointPair_iff.mp hself) x (M_T x), sq, mul_apply_eq_comp]
    _ = padicInner K x (x - h.isPadicAdjointable.adjoint (T x)) := by
      rw [h.defect_sq, _root_.sub_apply, one_apply_eq_self, mul_apply_eq_comp]
    _ = padicInner K x x - padicInner K (T x) (T x) := by
      rw [PadicInnerProductSpace.padicInner_sub_right,
        ← h.isPadicAdjointable.padicInner_map_left]
    _ = 0 := by rw [hx, sub_self]

/-- If `(M_T, M_Tstar)` is a magic defect pair for `T` and `T x = x`, then
`x - T* x = (M_T ^ 2) x`. -/
theorem IsMagicDefectPair.sub_adjoint_eq_defect_sq_of_fixed {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) {x : X} (hx : T x = x) :
    x - h.isPadicAdjointable.adjoint x = (M_T ^ 2) x := by
  rw [h.defect_sq, _root_.sub_apply, one_apply_eq_self, mul_apply_eq_comp, hx]

/-- At any fixed point `T x = x` of an operator with magic defect pair `(M_T, M_Tstar)`, `x` is
fixed by the p-adic adjoint `T*` if and only if `(M_T ^ 2) x = 0`. -/
theorem IsMagicDefectPair.adjoint_eq_self_iff_defect_sq_eq_zero_of_fixed
    {T M_T M_Tstar : X →L[K] X} (h : IsMagicDefectPair T M_T M_Tstar) {x : X} (hx : T x = x) :
    h.isPadicAdjointable.adjoint x = x ↔ (M_T ^ 2) x = 0 := by
  rw [← h.sub_adjoint_eq_defect_sq_of_fixed hx, sub_eq_zero, eq_comm]

/-- On an anisotropic p-adic inner product space `X`, every fixed point `T x = x` of a p-adic
magic contraction `T` is also fixed by its p-adic adjoint `T*`. -/
theorem IsMagicContraction.adjoint_apply_eq_of_fixed_of_isAnisotropic {T : X →L[K] X}
    (hT : IsMagicContraction T) (hAniso : PadicInnerProductSpace.IsAnisotropic K X)
    {x : X} (hx : T x = x) :
    hT.adjoint x = x := by
  rw [← isMagicContraction_defectPair_adjoint_eq hT,
    hT.isMagicDefectPair.adjoint_eq_self_iff_defect_sq_eq_zero_of_fixed hx, sq, mul_apply_eq_comp]
  have hMx : hT.defect x = 0 :=
    (PadicInnerProductSpace.isAnisotropic_iff.mp hAniso) (hT.defect x)
      (hT.isMagicDefectPair.padicInner_defect_self_eq_zero_of_fixed hx)
  rw [hMx, map_zero]

/-- If `x` is a fixed point `T x = x` of a p-adic magic contraction `T` and `hT.defect x = 0`, then
`hT.adjoint x = x`. -/
theorem IsMagicContraction.adjoint_apply_eq_of_fixed_of_defect_eq_zero {T : X →L[K] X}
    (hT : IsMagicContraction T) {x : X} (hx : T x = x) (hM : hT.defect x = 0) :
    hT.adjoint x = x := by
  rw [← isMagicContraction_defectPair_adjoint_eq hT,
    hT.isMagicDefectPair.adjoint_eq_self_iff_defect_sq_eq_zero_of_fixed hx, sq, mul_apply_eq_comp,
    hM, map_zero]

end FixedPoints

section PadicCounterexample

/-- The prime `5` as a `Fact`, enabling `ℚ_[5]` and `ℤ_[5]`. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The `2`-dimensional coordinate p-adic Hilbert space `Fin 2 → ℚ_[3]` is anisotropic, because
`-1` is not a square in `ℤ_[3] / 3ℤ_[3] ≅ ZMod 3`. -/
theorem isAnisotropic_fin_two_padic_three :
    PadicInnerProductSpace.IsAnisotropic ℚ_[3] (Fin 2 → ℚ_[3]) := by
  rw [PadicInnerProductSpace.isAnisotropic_iff]
  intro x hx
  rw [inner_fin_fun_eq, Fin.sum_univ_two] at hx
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 = 0 := by rw [hx1, mul_zero, add_zero] at hx; exact mul_self_eq_zero.mp hx
    funext j; fin_cases j <;> simp [hx0, hx1]
  · exfalso
    let u : ℚ_[3] := x 0 / x 1
    have hu_sq : u ^ 2 = -1 := by
      rw [sq, div_mul_div_comm, eq_neg_of_add_eq_zero_left hx, neg_div,
        div_self (mul_ne_zero hx1 hx1)]
    have hu_norm : ‖u‖ ≤ 1 := by
      have hsq : ‖u‖ * ‖u‖ = 1 := by rw [← sq, ← norm_pow, hu_sq, norm_neg, norm_one]
      nlinarith [norm_nonneg u]
    let z : ℤ_[3] := ⟨u, hu_norm⟩
    have hz : z ^ 2 + 1 = 0 := by
      apply Subtype.ext; push_cast; change u ^ 2 + 1 = 0; rw [hu_sq, neg_add_cancel]
    have hw : (PadicInt.toZMod z) ^ 2 + 1 = 0 := by
      simpa only [map_add, map_pow, map_one, map_zero] using congrArg PadicInt.toZMod hz
    exact (by decide : ∀ w : ZMod 3, w ^ 2 + 1 ≠ 0) (PadicInt.toZMod z) hw

/-- Using Hensel's lemma on `X ^ 2 + 1` at `2 ∈ ℤ_[5]`, there exists `i ∈ ℚ_[5]` satisfying
`i ^ 2 = -1` and `‖i‖ = 1`. -/
private theorem exists_sq_eq_neg_one_padic_five :
    ∃ i : ℚ_[5], i ^ 2 = -1 ∧ ‖i‖ = 1 := by
  let F : Polynomial ℤ_[5] := Polynomial.X ^ 2 + 1
  have haeval : F.aeval (2 : ℤ_[5]) = (5 : ℤ_[5]) := by
    simp only [F, map_add, map_pow, Polynomial.aeval_X, map_one]; norm_num
  have hderiv : F.derivative.aeval (2 : ℤ_[5]) = (4 : ℤ_[5]) := by
    simp only [F, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_one, add_zero, map_mul, map_natCast]; norm_num
  have hnorm5 : ‖(5 : ℤ_[5])‖ < 1 := (PadicInt.norm_lt_one_iff_dvd (5 : ℤ_[5])).mpr dvd_rfl
  have hnorm4 : ‖(4 : ℤ_[5])‖ = 1 := by
    change ‖((4 : ℕ) : ℚ_[5])‖ = 1; rw [Padic.norm_natCast_eq_one_iff]; decide
  have hhensel : ‖F.aeval (2 : ℤ_[5])‖ < ‖F.derivative.aeval (2 : ℤ_[5])‖ ^ 2 := by
    rw [haeval, hderiv, hnorm4, one_pow]; exact hnorm5
  obtain ⟨z, hz, -, -, -⟩ := hensels_lemma hhensel
  have hz_sq : (z : ℚ_[5]) ^ 2 = -1 := by
    have hz0 : z ^ 2 + 1 = 0 := by
      simpa only [F, map_add, map_pow, Polynomial.aeval_X, map_one] using hz
    have hq : (z : ℚ_[5]) ^ 2 + 1 = 0 := by
      simpa only [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_one, PadicInt.coe_zero] using
        congrArg ((↑) : ℤ_[5] → ℚ_[5]) hz0
    exact eq_neg_of_add_eq_zero_left hq
  have hz_norm : ‖(z : ℚ_[5])‖ = 1 := by
    have hsq : ‖(z : ℚ_[5])‖ ^ 2 = 1 := by rw [← norm_pow, hz_sq, norm_neg, norm_one]
    nlinarith [norm_nonneg (z : ℚ_[5])]
  exact ⟨(z : ℚ_[5]), hz_sq, hz_norm⟩

private def mat2CLM {K : Type*} [NontriviallyNormedField K] (a b c d : K) :
    (Fin 2 → K) →L[K] (Fin 2 → K) :=
  ContinuousLinearMap.pi fun j : Fin 2 ↦
    if (j : ℕ) = 0 then a • ContinuousLinearMap.proj 0 + b • ContinuousLinearMap.proj 1
    else c • ContinuousLinearMap.proj 0 + d • ContinuousLinearMap.proj 1

private theorem mat2CLM_apply_zero {K : Type*} [NontriviallyNormedField K] (a b c d : K)
    (v : Fin 2 → K) : mat2CLM a b c d v 0 = a * v 0 + b * v 1 := by simp [mat2CLM]

private theorem mat2CLM_apply_one {K : Type*} [NontriviallyNormedField K] (a b c d : K)
    (v : Fin 2 → K) : mat2CLM a b c d v 1 = c * v 0 + d * v 1 := by simp [mat2CLM]

private theorem isPadicAdjointPair_mat2CLM {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] (a b c d : K) :
    IsPadicAdjointPair (mat2CLM a b c d) (mat2CLM a c b d) := by
  rw [isPadicAdjointPair_iff]
  intro x y
  rw [inner_fin_fun_eq, inner_fin_fun_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    mat2CLM_apply_zero, mat2CLM_apply_one, mat2CLM_apply_zero, mat2CLM_apply_one]
  ring

private theorem mat2CLM_mul {K : Type*} [NontriviallyNormedField K]
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : K) :
    mat2CLM a₁ b₁ c₁ d₁ * mat2CLM a₂ b₂ c₂ d₂ =
      mat2CLM (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext v j
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, mul_apply_eq_comp, mat2CLM_apply_zero,
      mat2CLM_apply_one] <;> ring

/-- On the coordinate p-adic Hilbert space `Fin 2 → ℚ_[5]`, there exists a norm-contractive p-adic
magic contraction `T` (`‖T‖ ≤ 1`) and a nonzero vector `x` such that `T x = x` while
`hT.adjoint x ≠ x`. -/
theorem exists_magicContraction_fixedPoint_adjoint_ne_padic_five :
    ∃ (T : (Fin 2 → ℚ_[5]) →L[ℚ_[5]] (Fin 2 → ℚ_[5]))
      (hT : IsMagicContraction T) (x : Fin 2 → ℚ_[5]),
      ‖T‖ ≤ 1 ∧ x ≠ 0 ∧ T x = x ∧ hT.adjoint x ≠ x := by
  obtain ⟨i, hi_sq, hi_norm⟩ := exists_sq_eq_neg_one_padic_five
  let T : (Fin 2 → ℚ_[5]) →L[ℚ_[5]] (Fin 2 → ℚ_[5]) := mat2CLM 0 0 (i / 2) 1
  let Tstar : (Fin 2 → ℚ_[5]) →L[ℚ_[5]] (Fin 2 → ℚ_[5]) := mat2CLM 0 (i / 2) 0 1
  let M_T : (Fin 2 → ℚ_[5]) →L[ℚ_[5]] (Fin 2 → ℚ_[5]) := mat2CLM (-3 / 2) i i 1
  let M_Tstar : (Fin 2 → ℚ_[5]) →L[ℚ_[5]] (Fin 2 → ℚ_[5]) := mat2CLM 1 0 0 (1 / 2)
  have hTTstar : IsPadicAdjointPair T Tstar := isPadicAdjointPair_mat2CLM 0 0 (i / 2) 1
  have hMT : IsPadicSelfAdjoint M_T :=
    isPadicSelfAdjoint_iff.mpr (isPadicAdjointPair_mat2CLM (-3 / 2) i i 1)
  have hMTstar : IsPadicSelfAdjoint M_Tstar :=
    isPadicSelfAdjoint_iff.mpr (isPadicAdjointPair_mat2CLM 1 0 0 (1 / 2))
  have hsq1 : M_T ^ 2 = 1 - Tstar * T := by
    rw [sq, mat2CLM_mul, mat2CLM_mul]
    ext v j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, _root_.sub_apply,
      one_apply_eq_self, Pi.sub_apply, mat2CLM_apply_zero, mat2CLM_apply_one]
    · linear_combination ((5 / 4 : ℚ_[5]) * v 0) * hi_sq
    · linear_combination (v 1) * hi_sq
  have hsq2 : M_Tstar ^ 2 = 1 - T * Tstar := by
    rw [sq, mat2CLM_mul, mat2CLM_mul]
    ext v j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, _root_.sub_apply,
      one_apply_eq_self, Pi.sub_apply, mat2CLM_apply_zero, mat2CLM_apply_one]
    · ring
    · linear_combination ((1 / 4 : ℚ_[5]) * v 1) * hi_sq
  have hinter : T * M_T = M_Tstar * T := by
    rw [mat2CLM_mul, mat2CLM_mul]
    ext v j; fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, mat2CLM_apply_zero, mat2CLM_apply_one]
    · ring
    · linear_combination ((1 / 2 : ℚ_[5]) * v 1) * hi_sq
  have hpair : IsMagicDefectPair T M_T M_Tstar :=
    IsMagicDefectPair.of_isPadicAdjointPair hTTstar hMT hMTstar hsq1 hsq2 hinter
  have hT : IsMagicContraction T := isMagicContraction_iff.mpr ⟨M_T, M_Tstar, hpair⟩
  have hnorm2 : ‖(2 : ℚ_[5])‖ = 1 := by
    change ‖((2 : ℕ) : ℚ_[5])‖ = 1; rw [Padic.norm_natCast_eq_one_iff]; decide
  have hnormT : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro j; fin_cases j
    · simp [T, mat2CLM_apply_zero]
    · simp only [Fin.mk_one, T, mat2CLM_apply_one, one_mul]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (norm_le_pi_norm v 1))
      rw [norm_mul, norm_div, hi_norm, hnorm2, div_one, one_mul]; exact norm_le_pi_norm v 0
  let x : Fin 2 → ℚ_[5] := fun j ↦ if (j : ℕ) = 0 then 0 else 1
  have hx_ne : x ≠ 0 := fun hx0 ↦ by simpa [x] using congrFun hx0 1
  have hx_fix : T x = x := by
    funext j; fin_cases j <;> simp [T, x, mat2CLM_apply_zero, mat2CLM_apply_one]
  have hx_adj_ne : hT.adjoint x ≠ x := by
    rw [hT.isPadicAdjointPair.unique hTTstar]
    intro heq
    have h0 := congrFun heq 0
    simp only [Tstar, x, mat2CLM_apply_zero, Fin.val_zero, ↓reduceIte, mul_zero,
      Fin.val_one, one_ne_zero, mul_one, zero_add] at h0
    have hi_ne : i ≠ 0 := fun hi0 ↦ by rw [hi0, zero_pow two_ne_zero] at hi_sq; norm_num at hi_sq
    exact div_ne_zero hi_ne (by norm_num) h0
  exact ⟨T, hT, x, hnormT, hx_ne, hx_fix, hx_adj_ne⟩

/-- Refutation of the unconditioned fixed-point adjoint property on the isotropic p-adic Hilbert
space `Fin 2 → ℚ_[5]`: there exist a p-adic magic contraction `T` and a vector `x` with `T x = x`
such that `hT.adjoint x ≠ x`. -/
theorem not_forall_fixedPoint_adjoint_eq_padic_five :
    ¬ ∀ (T : (Fin 2 → ℚ_[5]) →L[ℚ_[5]] (Fin 2 → ℚ_[5]))
      (hT : IsMagicContraction T) (x : Fin 2 → ℚ_[5]),
      T x = x → hT.adjoint x = x := by
  intro hforall
  obtain ⟨T, hT, x, -, -, hx_fix, hx_adj_ne⟩ :=
    exists_magicContraction_fixedPoint_adjoint_ne_padic_five
  exact hx_adj_ne (hforall T hT x hx_fix)

end PadicCounterexample

end Papers.arxiv_2209_12012
