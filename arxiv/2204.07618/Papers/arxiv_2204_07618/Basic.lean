module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Halil Gümüş, Hamid Reza Moradi, and
   Mohammad Sababheh, "Operator inequalities via accretive transforms", arXiv:2204.07618 (v1),
   https://arxiv.org/abs/2204.07618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.WaveguideScattering.CayleyImpedance
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.RealImaginaryPart
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.InnerProductSpace.Modulus

import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# Accretive Transforms of Bounded Linear Operators

This module formalizes Section 1 of Gümüş, Moradi, and Sababheh,
*Operator inequalities via accretive transforms* (`arXiv:2204.07618v1`):
the Kantorovich-type quadratic operator transform
$$C_{M,m}(A) = (M I - A^*)(A - m I)$$
on the $C^*$-algebra $\mathcal{B}(\mathcal{H})$ of bounded linear operators on a complex Hilbert
space $\mathcal{H}$, together with dissipative and accretive-dissipative operator predicates
(alongside canonical `ContinuousLinearMap.IsAccretive`) and all seven foundational properties of
$C_{M,m}$ in Proposition 1.1.

## Main declarations

- `Papers.arxiv_2204_07618.accretiveTransform`: the operator transform
  $C_{M,m}(A) = (M I - A^*)(A - m I)$.
- `Papers.arxiv_2204_07618.isAccretive_iff_realPart_nonneg`: bridge between
  `ContinuousLinearMap.IsAccretive` and Loewner nonnegativity `0 ≤ (ℜ A : H →L[ℂ] H)`.
- `Papers.arxiv_2204_07618.IsDissipative`,
  `Papers.arxiv_2204_07618.IsAccretiveDissipative`: imaginary-part and joint
  accretive-dissipative operator classes on $\mathcal{B}(\mathcal{H})$.
- `Papers.arxiv_2204_07618.realPart_accretiveTransform_add_modulus_sq`: the identity
  $\mathfrak{R}C_{M,m}(A) + \left|A - \frac{M+m}{2}I\right|^2 = \left(\frac{M-m}{2}\right)^2 I$.
- `Papers.arxiv_2204_07618.smul_realPart_eq_realPart_accretiveTransform_add`: the identity
  $(M + m)\mathfrak{R}A = \mathfrak{R}C_{M,m}(A) + MmI + |A|^2$.
- `Papers.arxiv_2204_07618.accretiveTransform_adjoint_eq_adjoint_iff`,
  `Papers.arxiv_2204_07618.accretiveTransform_eq_adjoint_iff`,
  `Papers.arxiv_2204_07618.isAccretive_accretiveTransform_modulus_iff`,
  `Papers.arxiv_2204_07618.realPart_accretiveTransform_le`,
  `Papers.arxiv_2204_07618.realPart_accretiveTransform_I_smul_adjoint_le`,
  `Papers.arxiv_2204_07618.isDissipative_accretiveTransform_iff`,
  `Papers.arxiv_2204_07618.isAccretive_of_isAccretive_accretiveTransform`,
  `Papers.arxiv_2204_07618.isAccretiveDissipative_of_isAccretiveDissipative_accretiveTransform`:
  Proposition 1.1(1)–(7).

## Source correspondence

- `main.tex` (Section 1):
  - Display (1.1) and Section 1 terminology: `accretiveTransform`,
    `ContinuousLinearMap.IsAccretive`, `IsDissipative`, `IsAccretiveDissipative`,
    `ContinuousLinearMap.IsStrictPositiveForm`, `realPart_adjoint`, `imaginaryPart_adjoint`,
    `realPart_I_smul_adjoint`, `modulus_I_smul_adjoint`, `modulus_I_smul`.
  -  (Proposition 1.1):
    - `(1)`: `accretiveTransform_adjoint_eq_adjoint_iff`.
    - `(2)`: `accretiveTransform_eq_adjoint_iff`.
    - `(3)`: `isAccretive_accretiveTransform_modulus_iff`.
    - `(4)` and : `realPart_accretiveTransform_add_modulus_sq`,
      `realPart_accretiveTransform_le`, `realPart_accretiveTransform_I_smul_adjoint_le`.
    - `(5)`: `isDissipative_accretiveTransform_iff`.
    - `(6)`: `isAccretive_of_isAccretive_accretiveTransform`.
    - `(7)`: `isAccretiveDissipative_of_isAccretiveDissipative_accretiveTransform`.

## Formalization Notes

None in Section 1; in Proposition 1.1(6)–(7), the positivity condition `0 ≤ m` from the
definition of $C_{M,m}$ ($M > m > 0$) is stated explicitly as `0 ≤ m` with `m < M`.
-/

public section

open scoped InnerProduct InnerProductSpace ComplexStarModule

namespace ContinuousLinearMap
export PaperLib.ContinuousLinearMap (IsAccretive)
end ContinuousLinearMap

namespace Papers.arxiv_2204_07618

open ContinuousLinearMap

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a bounded operator `A : H →L[ℂ] H` on a complete complex Hilbert space, `A.IsAccretive`
is equivalent to Loewner nonnegativity `0 ≤ (ℜ A : H →L[ℂ] H)`. -/
theorem isAccretive_iff_realPart_nonneg (A : H →L[ℂ] H) :
    A.IsAccretive ↔ 0 ≤ (ℜ A : H →L[ℂ] H) := by
  rw [PaperLib.ContinuousLinearMap.isAccretive_iff, nonneg_iff_isPositive, isPositive_def',
    and_iff_right (show IsSelfAdjoint (ℜ A : H →L[ℂ] H) from (ℜ A).2)]
  refine forall_congr' fun x ↦ ?_
  rw [reApplyInnerSelf_apply, realPart_apply_coe, smul_apply, add_apply,
    ← Complex.coe_smul (2 : ℝ)⁻¹, inner_smul_left, inner_add_left, Complex.conj_ofReal]
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, zero_mul, sub_zero]
  change 0 ≤ RCLike.re ⟪x, A x⟫_ℂ ↔
    0 ≤ (2 : ℝ)⁻¹ * (RCLike.re ⟪A x, x⟫_ℂ + RCLike.re ⟪(star A) x, x⟫_ℂ)
  rw [star_eq_adjoint, adjoint_inner_left, inner_re_symm (x := x) (y := A x),
    inner_re_symm (x := A x) (y := x)]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- A bounded operator `A : H →L[ℂ] H` is *dissipative* if its imaginary part `ℑ A` is positive
semi-definite (`0 ≤ (ℑ A : H →L[ℂ] H)`). -/
@[expose] def IsDissipative (A : H →L[ℂ] H) : Prop :=
  0 ≤ (ℑ A : H →L[ℂ] H)

/-- Definitional unfolding of `IsDissipative`. -/
theorem isDissipative_def (A : H →L[ℂ] H) :
    IsDissipative A = (0 ≤ (ℑ A : H →L[ℂ] H)) :=
  rfl

/-- Characterizing `IsDissipative A` by Loewner nonnegativity of `ℑ A`. -/
@[simp, grind =]
theorem isDissipative_iff (A : H →L[ℂ] H) : IsDissipative A ↔ 0 ≤ (ℑ A : H →L[ℂ] H) :=
  Iff.rfl

/-- A bounded operator `A : H →L[ℂ] H` is *accretive-dissipative* if both `ℜ A ≥ 0` and
`ℑ A ≥ 0`. -/
@[expose] def IsAccretiveDissipative (A : H →L[ℂ] H) : Prop :=
  A.IsAccretive ∧ IsDissipative A

/-- Definitional unfolding of `IsAccretiveDissipative`. -/
theorem isAccretiveDissipative_def (A : H →L[ℂ] H) :
    IsAccretiveDissipative A = (A.IsAccretive ∧ IsDissipative A) :=
  rfl

/-- Characterizing `IsAccretiveDissipative A` as `A.IsAccretive ∧ IsDissipative A`. -/
@[simp, grind =]
theorem isAccretiveDissipative_iff (A : H →L[ℂ] H) :
    IsAccretiveDissipative A ↔ A.IsAccretive ∧ IsDissipative A :=
  Iff.rfl

/-- The Kantorovich-type quadratic operator transform
`C_{M,m}(A) = (M • 1 - A†) ∘L (A - m • 1)` on bounded operators `A : H →L[ℂ] H`. -/
@[expose] noncomputable def accretiveTransform (M m : ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  ((M : ℂ) • (1 : H →L[ℂ] H) - A†) ∘L (A - (m : ℂ) • (1 : H →L[ℂ] H))

/-- Definitional unfolding of `accretiveTransform`. -/
theorem accretiveTransform_def (M m : ℝ) (A : H →L[ℂ] H) :
    accretiveTransform M m A =
      ((M : ℂ) • (1 : H →L[ℂ] H) - A†) ∘L (A - (m : ℂ) • (1 : H →L[ℂ] H)) :=
  rfl

/-- Pointwise evaluation of `accretiveTransform M m A`. -/
@[simp, grind =]
theorem accretiveTransform_apply (M m : ℝ) (A : H →L[ℂ] H) (x : H) :
    accretiveTransform M m A x = (M : ℂ) • (A x - (m : ℂ) • x) - (A†) (A x - (m : ℂ) • x) := by
  simp only [accretiveTransform_def, comp_apply, sub_apply, smul_apply, one_apply_eq_self]

end Definitions

section AuxiliaryIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Expanded algebraic form of `accretiveTransform M m A`. -/
theorem accretiveTransform_eq_sub_add (M m : ℝ) (A : H →L[ℂ] H) :
    accretiveTransform M m A =
      (M : ℂ) • A - ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) - A† ∘L A + (m : ℂ) • A† := by
  rw [accretiveTransform_def, ← mul_def, ← mul_def, sub_mul, mul_sub, mul_sub,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, mul_one, smul_smul, Complex.ofReal_mul, mul_comm (m : ℂ) (M : ℂ)]
  abel

/-- Adjoint of `accretiveTransform M m A`. -/
theorem adjoint_accretiveTransform (M m : ℝ) (A : H →L[ℂ] H) :
    (accretiveTransform M m A)† =
      (M : ℂ) • A† - ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) - A† ∘L A + (m : ℂ) • A := by
  conv_lhs => rw [accretiveTransform_eq_sub_add]
  simp only [map_add, map_sub, map_smulₛₗ, adjoint_comp, adjoint_adjoint, adjoint_one,
    Complex.conj_ofReal]

/-- The real part of `A†` equals the real part of `A`. -/
theorem realPart_adjoint (A : H →L[ℂ] H) : ℜ (A†) = ℜ A := by
  ext x
  simp only [realPart_apply_coe, ← star_eq_adjoint, star_star, add_comm]

/-- The imaginary part of `A†` equals `-ℑ A`. -/
theorem imaginaryPart_adjoint (A : H →L[ℂ] H) : ℑ (A†) = -ℑ A := by
  ext x
  simp only [imaginaryPart_apply_coe, ← star_eq_adjoint, star_star, AddSubgroup.coe_neg,
    ← neg_sub A (star A), smul_neg]

/-- The real part of `Complex.I • A†` equals the imaginary part of `A`. -/
theorem realPart_I_smul_adjoint (A : H →L[ℂ] H) : ℜ (Complex.I • A†) = ℑ A := by
  simp [realPart_smul, realPart_adjoint, imaginaryPart_adjoint]

/-- The modulus of `Complex.I • A†` equals the modulus of `A†`. -/
theorem modulus_I_smul_adjoint (A : H →L[ℂ] H) : (Complex.I • A†).modulus = (A†).modulus := by
  refine (eq_modulus_iff.mpr ⟨(A†).isPositive_modulus, ?_⟩).symm
  rw [map_smulₛₗ, Complex.conj_I, smul_comp, comp_smul, smul_smul, neg_mul,
    Complex.I_mul_I, neg_neg, one_smul, modulus_comp_modulus]

/-- The modulus of `Complex.I • A` equals the modulus of `A`. -/
theorem modulus_I_smul (A : H →L[ℂ] H) : (Complex.I • A).modulus = A.modulus := by
  refine (eq_modulus_iff.mpr ⟨A.isPositive_modulus, ?_⟩).symm
  rw [map_smulₛₗ, Complex.conj_I, smul_comp, comp_smul, smul_smul, neg_mul,
    Complex.I_mul_I, neg_neg, one_smul, modulus_comp_modulus]

/-- Every positive operator `P ≥ 0` satisfies `P ≤ ‖P‖ • (1 : H →L[ℂ] H)`. -/
theorem le_opNorm_smul_one_of_nonneg {P : H →L[ℂ] H} (hP : 0 ≤ P) :
    P ≤ (‖P‖ : ℂ) • (1 : H →L[ℂ] H) := by
  have hPpos := nonneg_iff_isPositive.mp hP
  have hsa : IsSelfAdjoint ((‖P‖ : ℂ) • (1 : H →L[ℂ] H) - P) := by
    rw [IsSelfAdjoint, star_eq_adjoint, map_sub, map_smulₛₗ, adjoint_one,
      Complex.conj_ofReal, hPpos.isSelfAdjoint.adjoint_eq]
  refine sub_nonneg.mp (nonneg_iff_isPositive.mpr (isPositive_def'.mpr ⟨hsa, fun x ↦ ?_⟩))
  rw [reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub, sub_nonneg,
    smul_apply, one_apply_eq_self, inner_smul_left, Complex.conj_ofReal]
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  change RCLike.re ⟪P x, x⟫_ℂ ≤ ‖P‖ * RCLike.re ⟪x, x⟫_ℂ
  rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hle : RCLike.re ⟪P x, x⟫_ℂ ≤ ‖P‖ * ‖x‖ ^ 2 :=
    (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <| by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (P.le_opNorm x) (norm_nonneg x)
  exact hle

/-- The square of any self-adjoint operator is Loewner nonnegative. -/
theorem isSelfAdjoint_sq_nonneg {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) : 0 ≤ S ^ 2 := by
  refine nonneg_iff_isPositive.mpr ?_
  simpa only [sq, mul_def, hS.adjoint_eq] using isPositive_adjoint_comp_self S

end AuxiliaryIdentities

section Proposition1_1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Proposition 1.1(1)**: `C_{M,m}(A†) = (C_{M,m}(A))†` if and
only if `A` is normal (`IsStarNormal A`). -/
theorem accretiveTransform_adjoint_eq_adjoint_iff (M m : ℝ) (A : H →L[ℂ] H) :
    accretiveTransform M m (A†) = (accretiveTransform M m A)† ↔ IsStarNormal A := by
  have hdiff : accretiveTransform M m (A†) - (accretiveTransform M m A)† =
      A.modulus ^ 2 - (A†).modulus ^ 2 := by
    rw [adjoint_accretiveTransform, accretiveTransform_eq_sub_add, adjoint_adjoint, sq, sq,
      mul_def, mul_def, modulus_comp_modulus, modulus_comp_modulus, adjoint_adjoint]
    abel
  rw [← sub_eq_zero, hdiff, sub_eq_zero, sq, sq, mul_def, mul_def, modulus_comp_modulus,
    modulus_comp_modulus, adjoint_adjoint, isStarNormal_iff, Commute, SemiconjBy,
    star_eq_adjoint, mul_def, mul_def]

/-- **Proposition 1.1(2)**: for `m < M`,
`C_{M,m}(A) = (C_{M,m}(A))†` if and only if `A` is self-adjoint (`IsSelfAdjoint A`). -/
theorem accretiveTransform_eq_adjoint_iff {M m : ℝ} (hmM : m < M) (A : H →L[ℂ] H) :
    accretiveTransform M m A = (accretiveTransform M m A)† ↔ IsSelfAdjoint A := by
  have hdiff : accretiveTransform M m A - (accretiveTransform M m A)† =
      ((M - m : ℝ) : ℂ) • (A - A†) := by
    rw [adjoint_accretiveTransform, accretiveTransform_eq_sub_add, Complex.ofReal_sub, sub_smul,
      smul_sub, smul_sub]
    abel
  have hne : ((M - m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hmM.ne')
  rw [← sub_eq_zero, hdiff, smul_eq_zero, or_iff_right hne, sub_eq_zero, IsSelfAdjoint,
    star_eq_adjoint, eq_comm]

/-- **Proposition 1.1(3)**: for `m < M`, `C_{M,m}(|A|)` is accretive
if and only if `m • 1 ≤ |A| ≤ M • 1`. -/
theorem isAccretive_accretiveTransform_modulus_iff {M m : ℝ} (hmM : m < M) (A : H →L[ℂ] H) :
    IsAccretive (accretiveTransform M m A.modulus) ↔
      (m : ℂ) • (1 : H →L[ℂ] H) ≤ A.modulus ∧ A.modulus ≤ (M : ℂ) • (1 : H →L[ℂ] H) := by
  have hsa : IsSelfAdjoint (accretiveTransform M m A.modulus) :=
    ((accretiveTransform_eq_adjoint_iff hmM A.modulus).mpr A.isSelfAdjoint_modulus).symm
  rw [isAccretive_iff_realPart_nonneg, hsa.coe_realPart, accretiveTransform_def, A.adjoint_modulus]
  have : IsSelfAdjoint A.modulus := A.isSelfAdjoint_modulus
  have h1 : (M : ℂ) • (1 : H →L[ℂ] H) = algebraMap ℝ (H →L[ℂ] H) M := by
    rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  have h2 : (m : ℂ) • (1 : H →L[ℂ] H) = algebraMap ℝ (H →L[ℂ] H) m := by
    rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  have hprod : ((M : ℂ) • (1 : H →L[ℂ] H) - A.modulus) ∘L
      (A.modulus - (m : ℂ) • (1 : H →L[ℂ] H)) =
      cfc (fun t : ℝ ↦ (M - t) * (t - m)) A.modulus := by
    rw [h1, h2, ← mul_def,
      cfc_mul (fun t : ℝ ↦ M - t) (fun t : ℝ ↦ t - m) A.modulus,
      cfc_sub (fun _ : ℝ ↦ M) (fun t : ℝ ↦ t) A.modulus,
      cfc_sub (fun t : ℝ ↦ t) (fun _ : ℝ ↦ m) A.modulus,
      cfc_const M A.modulus, cfc_const m A.modulus, cfc_id' ℝ A.modulus]
  rw [hprod, cfc_nonneg_iff (fun t : ℝ ↦ (M - t) * (t - m)) A.modulus,
    h1, h2, algebraMap_le_iff_le_spectrum, le_algebraMap_iff_spectrum_le]
  refine ⟨fun h ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, fun ⟨hlo, hhi⟩ t ht ↦ ?_⟩
  · have hpos := h t ht
    by_contra hlt
    push Not at hlt
    have hneg : (M - t) * (t - m) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  · have hpos := h t ht
    by_contra hlt
    push Not at hlt
    have hneg : (M - t) * (t - m) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  · exact mul_nonneg (sub_nonneg.mpr (hhi t ht)) (sub_nonneg.mpr (hlo t ht))

/-- **Equation (1.5)** in Proposition 1.1(4):
`ℜ C_{M,m}(A) + |A - ((M + m) / 2) • 1|^2 = ((M - m) / 2)^2 • 1`. -/
theorem realPart_accretiveTransform_add_modulus_sq (M m : ℝ) (A : H →L[ℂ] H) :
    (ℜ (accretiveTransform M m A) : H →L[ℂ] H) +
        (A - (((M + m) / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)).modulus ^ 2 =
      ((((M - m) / 2) ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have hre : (ℜ (accretiveTransform M m A) : H →L[ℂ] H) =
      (((M + m) / 2 : ℝ) : ℂ) • (A + A†) - ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) -
        A.modulus ^ 2 := by
    rw [realPart_apply_coe, star_eq_adjoint, adjoint_accretiveTransform,
      accretiveTransform_eq_sub_add, ← Complex.coe_smul, sq, mul_def, modulus_comp_modulus]
    push_cast
    module
  set c : ℝ := (M + m) / 2
  have hmod : (A - (c : ℂ) • (1 : H →L[ℂ] H)).modulus ^ 2 =
      A.modulus ^ 2 - (c : ℂ) • (A + A†) + ((c ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [sq, mul_def, modulus_comp_modulus, sq, mul_def, modulus_comp_modulus, map_sub,
      map_smulₛₗ, adjoint_one, Complex.conj_ofReal,
      ← mul_def, ← mul_def, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_one,
      smul_smul, smul_add, Complex.ofReal_pow, sq, mul_def]
    abel
  rw [hre, hmod]
  dsimp only [c]
  push_cast
  module

/-- **Equation (2.3)**:
`(M + m) • (ℜ A : H →L[ℂ] H) = (ℜ C_{M,m}(A) : H →L[ℂ] H) + (M * m) • 1 + A.modulus ^ 2`. -/
theorem smul_realPart_eq_realPart_accretiveTransform_add (M m : ℝ) (A : H →L[ℂ] H) :
    ((M + m : ℝ) : ℂ) • (ℜ A : H →L[ℂ] H) =
      (ℜ (accretiveTransform M m A) : H →L[ℂ] H) +
        ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) + A.modulus ^ 2 := by
  have h1 := realPart_accretiveTransform_add_modulus_sq M m A
  set c : ℝ := (M + m) / 2
  have hmod : (A - (c : ℂ) • (1 : H →L[ℂ] H)).modulus ^ 2 =
      A.modulus ^ 2 - ((M + m : ℝ) : ℂ) • (ℜ A : H →L[ℂ] H) +
        ((c ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [sq, mul_def, modulus_comp_modulus, sq, mul_def, modulus_comp_modulus, map_sub,
      map_smulₛₗ, adjoint_one, Complex.conj_ofReal,
      ← mul_def, ← mul_def, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_one,
      smul_smul, Complex.ofReal_pow, sq, realPart_apply_coe, ← Complex.coe_smul, smul_smul,
      mul_def]
    dsimp only [c]
    push_cast
    module
  rw [hmod] at h1
  have h0 : (ℜ (accretiveTransform M m A) : H →L[ℂ] H) +
      (A.modulus ^ 2 - ((M + m : ℝ) : ℂ) • (ℜ A : H →L[ℂ] H) +
        ((c ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) -
      ((((M - m) / 2) ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) = 0 := sub_eq_zero.mpr h1
  refine eq_of_sub_eq_zero ?_
  calc ((M + m : ℝ) : ℂ) • (ℜ A : H →L[ℂ] H) -
        ((ℜ (accretiveTransform M m A) : H →L[ℂ] H) +
          ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) + A.modulus ^ 2)
      = -((ℜ (accretiveTransform M m A) : H →L[ℂ] H) +
          (A.modulus ^ 2 - ((M + m : ℝ) : ℂ) • (ℜ A : H →L[ℂ] H) +
            ((c ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) -
          ((((M - m) / 2) ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by
        dsimp only [c]
        push_cast
        module
    _ = -0 := by rw [h0]
    _ = 0 := neg_zero

/-- **Proposition 1.1(4), part 1**:
`ℜ C_{M,m}(A) ≤ ((M - m) / 2)^2 • 1`. -/
theorem realPart_accretiveTransform_le (M m : ℝ) (A : H →L[ℂ] H) :
    (ℜ (accretiveTransform M m A) : H →L[ℂ] H) ≤
      ((((M - m) / 2) ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have hsq_nn : 0 ≤ (A - (((M + m) / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)).modulus ^ 2 :=
    isSelfAdjoint_sq_nonneg (A - (((M + m) / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)).isSelfAdjoint_modulus
  have hid := realPart_accretiveTransform_add_modulus_sq M m A
  calc (ℜ (accretiveTransform M m A) : H →L[ℂ] H)
      ≤ (ℜ (accretiveTransform M m A) : H →L[ℂ] H) +
          (A - (((M + m) / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)).modulus ^ 2 :=
        le_add_of_nonneg_right hsq_nn
    _ = ((((M - m) / 2) ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := hid

/-- **Proposition 1.1(4), part 2**:
`ℜ C_{M,m}(Complex.I • A†) ≤ ((M - m) / 2)^2 • 1`. -/
theorem realPart_accretiveTransform_I_smul_adjoint_le (M m : ℝ) (A : H →L[ℂ] H) :
    (ℜ (accretiveTransform M m (Complex.I • A†)) : H →L[ℂ] H) ≤
      ((((M - m) / 2) ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) :=
  realPart_accretiveTransform_le M m (Complex.I • A†)

/-- Exact imaginary part formula `ℑ C_{M,m}(A) = (M - m) • ℑ A`. -/
theorem imaginaryPart_accretiveTransform (M m : ℝ) (A : H →L[ℂ] H) :
    (ℑ (accretiveTransform M m A) : H →L[ℂ] H) = ((M - m : ℝ) : ℂ) • (ℑ A : H →L[ℂ] H) := by
  have hdiff : accretiveTransform M m A - (accretiveTransform M m A)† =
      ((M - m : ℝ) : ℂ) • (A - A†) := by
    rw [adjoint_accretiveTransform, accretiveTransform_eq_sub_add, Complex.ofReal_sub, sub_smul,
      smul_sub, smul_sub]
    abel
  simp only [imaginaryPart_apply_coe, star_eq_adjoint, hdiff]
  module

/-- **Proposition 1.1(5)**: for `m < M`, `C_{M,m}(A)` is
dissipative (`ℑ C_{M,m}(A) ≥ 0`) if and only if `A` is dissipative (`ℑ A ≥ 0`). -/
theorem isDissipative_accretiveTransform_iff {M m : ℝ} (hmM : m < M) (A : H →L[ℂ] H) :
    IsDissipative (accretiveTransform M m A) ↔ IsDissipative A := by
  have hpos : 0 < M - m := sub_pos.mpr hmM
  rw [isDissipative_iff, isDissipative_iff, imaginaryPart_accretiveTransform]
  change 0 ≤ (M - m) • (ℑ A : H →L[ℂ] H) ↔ 0 ≤ (ℑ A : H →L[ℂ] H)
  exact ⟨fun h ↦ by
    have hsmul := smul_le_smul_of_nonneg_left h (inv_nonneg.mpr hpos.le)
    simpa [smul_smul, inv_mul_cancel₀ hpos.ne'] using hsmul,
    fun h ↦ smul_nonneg hpos.le h⟩

/-- **Proposition 1.1(6)**: for `0 ≤ m < M`, if `C_{M,m}(A)` is
accretive (`ℜ C_{M,m}(A) ≥ 0`), then `A` is accretive (`ℜ A ≥ 0`). -/
theorem isAccretive_of_isAccretive_accretiveTransform {M m : ℝ} (hm : 0 ≤ m) (hmM : m < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m A)) : IsAccretive A := by
  have hsum_pos : 0 < M + m := by linarith
  have hprod_nn : 0 ≤ ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    change 0 ≤ (M * m) • (1 : H →L[ℂ] H)
    exact smul_nonneg (mul_nonneg (by linarith) hm) zero_le_one
  have hsq_nn : 0 ≤ A.modulus ^ 2 := isSelfAdjoint_sq_nonneg A.isSelfAdjoint_modulus
  have hrhs_nn : 0 ≤ (M + m) • (ℜ A : H →L[ℂ] H) := by
    change 0 ≤ ((M + m : ℝ) : ℂ) • (ℜ A : H →L[ℂ] H)
    rw [smul_realPart_eq_realPart_accretiveTransform_add]
    exact add_nonneg (add_nonneg ((isAccretive_iff_realPart_nonneg _).mp hC) hprod_nn) hsq_nn
  have hsmul := smul_le_smul_of_nonneg_left hrhs_nn (inv_nonneg.mpr hsum_pos.le)
  rw [isAccretive_iff_realPart_nonneg]
  simpa [smul_smul, inv_mul_cancel₀ hsum_pos.ne'] using hsmul

/-- **Proposition 1.1(7)**: for `0 ≤ m < M`, if `C_{M,m}(A)` is
accretive-dissipative, then `A` is accretive-dissipative. -/
theorem isAccretiveDissipative_of_isAccretiveDissipative_accretiveTransform {M m : ℝ}
    (hm : 0 ≤ m) (hmM : m < M) {A : H →L[ℂ] H}
    (hC : IsAccretiveDissipative (accretiveTransform M m A)) : IsAccretiveDissipative A :=
  ⟨isAccretive_of_isAccretive_accretiveTransform hm hmM hC.1,
    (isDissipative_accretiveTransform_iff hmM A).mp hC.2⟩

end Proposition1_1

end Papers.arxiv_2204_07618
