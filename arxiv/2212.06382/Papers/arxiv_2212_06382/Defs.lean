module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Hamid Reza Moradi, "New
   Orders Among Hilbert Space Operators", arXiv:2212.06382 (v2),
   https://arxiv.org/abs/2212.06382. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Analysis.InnerProductSpace.Modulus

import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.Basic
import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.BlockFormula
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Definitions and Section 1 Preliminaries for `arXiv:2212.06382`

This module establishes paper-specific Cartesian real/imaginary part (`ℜ`, `ℑ` from
`Mathlib.LinearAlgebra.Complex.Module`) identities and defines the semi-hyponormal and
`(α, β)`-normal operator classes for Mohammad Sababheh and Hamid Reza Moradi,
*"New orders among Hilbert space operators"*, `arXiv:2212.06382v2`.

Section 1 block-operator and matrix singular-value wrappers live in `SectionOneLemmas.lean` and
`SectionOneMatrix.lean`; numerical-radius bounds on `ℜ`/`ℑ` live in `NumericalRadius.lean`.

All declarations live strictly in `namespace Papers.arxiv_2212_06382` under standard Lean axioms.

## Main declarations

* `realPart_adjoint_arg`, `imaginaryPart_adjoint_arg`, `realPart_smul_I`, `imaginaryPart_smul_I`,
  `realPart_eq_self_of_isSelfAdjoint`, `realPart_sub_I_smul_imaginaryPart`,
  `realPart_sq_add_imaginaryPart_sq_modulus`, `realPart_sq_sub_realPart_sq`,
  `inner_realPart_self`, `inner_imaginaryPart_self`, `re_inner_realPart_self`,
  `re_inner_imaginaryPart_self`, `norm_inner_self_sq_eq_realPart_sq_add_imaginaryPart_sq`,
  `two_mul_norm_realPart_le`.
* `SemiHyponormal`, `semiHyponormal_iff`, `semiHyponormal_of_isStarNormal`,
  `semiHyponormal_one`, `AlphaBetaNormal`, `alphaBetaNormal_iff`, `AlphaBetaNormal.pos_left`,
  `AlphaBetaNormal.nonneg_left`, `AlphaBetaNormal.le_one`, `AlphaBetaNormal.one_le`,
  `AlphaBetaNormal.lower`, `AlphaBetaNormal.upper`, `alphaBetaNormal_one`,
  `AlphaBetaNormal.modulus_lower`, `AlphaBetaNormal.modulus_upper`,
  `AlphaBetaNormal.modulus_le_inv_smul`, `AlphaBetaNormal.modulus_sq_le_inv_sq_smul`.

## Source correspondence

Corresponds to Section 1 (`main.tex:56-205`, `arXiv:2212.06382v2`) of Sababheh–Moradi:
* `\mathcal{R}T`, `\mathcal{I}T` (`main.tex:70-73`): canonical `realPart`/`imaginaryPart`
  (`ℜ T`, `ℑ T`) from `Mathlib.LinearAlgebra.Complex.Module`,
  `realPart_sq_add_imaginaryPart_sq_modulus`, `realPart_sq_sub_realPart_sq`,
  `norm_inner_self_sq_eq_realPart_sq_add_imaginaryPart_sq`, `two_mul_norm_realPart_le`.
* Semi-hyponormal and `(\alpha, \beta)`-normal definitions (`main.tex:198-204`):
  `SemiHyponormal`, `AlphaBetaNormal`.

## Counterexamples

Introductory counterexamples (`\eqref{eq_amgm_order_wrong}`, `\eqref{eq_R_question}`,
`\mathcal{R}T \le |T|`) and downstream formalization counterexamples live in
`Papers/arxiv_2212_06382/Errata.lean` and `Papers/arxiv_2212_06382/ErrataComplexSum.lean`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap
open scoped ComplexConjugate ComplexStarModule InnerProduct InnerProductSpace

namespace Papers.arxiv_2212_06382

/-! ### Part A: Operator Real and Imaginary Parts and Cartesian Identities -/

section RealImag

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Taking the adjoint preserves the real part: `\mathcal{R}(T^*) = \mathcal{R}T`. -/
theorem realPart_adjoint_arg (T : H →L[ℂ] H) :
    (ℜ (T†) : H →L[ℂ] H) = (ℜ T : H →L[ℂ] H) := by
  rw [realPart_apply_coe, realPart_apply_coe, star_eq_adjoint, star_eq_adjoint,
    adjoint_adjoint, add_comm]

/-- Taking the adjoint negates the imaginary part: `\mathcal{I}(T^*) = -\mathcal{I}T`. -/
theorem imaginaryPart_adjoint_arg (T : H →L[ℂ] H) :
    (ℑ (T†) : H →L[ℂ] H) = -(ℑ T : H →L[ℂ] H) := by
  rw [imaginaryPart_apply_coe, imaginaryPart_apply_coe, star_eq_adjoint, star_eq_adjoint,
    adjoint_adjoint, ← neg_sub T (T†), smul_neg, smul_neg]

/-- Multiplication by `i` maps the real part to `-\mathcal{I}T`. -/
theorem realPart_smul_I (T : H →L[ℂ] H) :
    (ℜ (Complex.I • T) : H →L[ℂ] H) = -(ℑ T : H →L[ℂ] H) := by
  rw [realPart_I_smul]
  rfl

/-- Multiplication by `i` maps the imaginary part to `\mathcal{R}T`. -/
theorem imaginaryPart_smul_I (T : H →L[ℂ] H) :
    (ℑ (Complex.I • T) : H →L[ℂ] H) = (ℜ T : H →L[ℂ] H) := by
  rw [imaginaryPart_I_smul]

/-- The real part of a self-adjoint operator equals itself. -/
theorem realPart_eq_self_of_isSelfAdjoint {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    (ℜ T : H →L[ℂ] H) = T :=
  hT.coe_realPart

/-- Adjoint Cartesian decomposition `T^* = \mathcal{R}T - i \mathcal{I}T`. -/
theorem realPart_sub_I_smul_imaginaryPart (T : H →L[ℂ] H) :
    (ℜ T : H →L[ℂ] H) - Complex.I • (ℑ T : H →L[ℂ] H) = T† := by
  have hT : T = (ℜ T : H →L[ℂ] H) + Complex.I • (ℑ T : H →L[ℂ] H) :=
    (realPart_add_I_smul_imaginaryPart T).symm
  have h1 : star T = star ((ℜ T : H →L[ℂ] H) + Complex.I • (ℑ T : H →L[ℂ] H)) := congrArg star hT
  simpa [star_eq_adjoint, (ℜ T).2.star_eq, (ℑ T).2.star_eq, star_smul, Complex.star_def,
    sub_eq_add_neg] using h1.symm

/-- Pythagorean identity `(\mathcal{R}T)^2 + (\mathcal{I}T)^2 = \frac{1}{2}(|T|^2 + |T^*|^2)`. -/
theorem realPart_sq_add_imaginaryPart_sq_modulus (T : H →L[ℂ] H) :
    (ℜ T : H →L[ℂ] H) ^ 2 + (ℑ T : H →L[ℂ] H) ^ 2 =
      ((2⁻¹ : ℝ) : ℂ) • (T.modulus ^ 2 + (T†).modulus ^ 2) := by
  have hT : T.modulus ^ 2 = T† ∘L T := by
    rw [pow_two, ContinuousLinearMap.mul_def, T.modulus_comp_modulus]
  have hTs : (T†).modulus ^ 2 = T ∘L T† := by
    rw [pow_two, ContinuousLinearMap.mul_def, (T†).modulus_comp_modulus, adjoint_adjoint]
  rw [PaperLib.ContinuousLinearMap.realPart_sq_add_imaginaryPart_sq, hT, hTs, Complex.coe_smul,
    one_div]

/-- Identity `(\mathcal{R}T)^2 - \mathcal{R}(T^2) = (\mathcal{I}T)^2`. -/
theorem realPart_sq_sub_realPart_sq (T : H →L[ℂ] H) :
    (ℜ T : H →L[ℂ] H) ^ 2 - (ℜ (T ^ 2) : H →L[ℂ] H) = (ℑ T : H →L[ℂ] H) ^ 2 := by
  have hadj2 : (T ^ 2)† = T† ^ 2 := by
    rw [← star_eq_adjoint, star_pow, star_eq_adjoint]
  rw [PaperLib.ContinuousLinearMap.realPart_eq_half_add_adjoint,
    PaperLib.ContinuousLinearMap.realPart_eq_half_add_adjoint,
    PaperLib.ContinuousLinearMap.imaginaryPart_eq_neg_I_div_two_sub_adjoint, hadj2]
  ext x
  simp only [pow_two, ContinuousLinearMap.mul_def, comp_apply, sub_apply, smul_apply,
    add_apply, map_smul, map_add, map_sub, smul_add, smul_sub, smul_smul]
  have hc : -(Complex.I / 2) * -(Complex.I / 2) = -(4⁻¹ : ℂ) := by
    calc
      -(Complex.I / 2) * -(Complex.I / 2) = (Complex.I * Complex.I) / 4 := by ring
      _ = -(4⁻¹ : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [hc]
  module

/-- Diagonal inner product of the real part:
`\langle x, \mathcal{R}T x\rangle = \mathrm{Re}\langle x, T x\rangle`. -/
theorem inner_realPart_self (T : H →L[ℂ] H) (x : H) :
    ⟪x, (ℜ T : H →L[ℂ] H) x⟫_ℂ = ((⟪x, T x⟫_ℂ).re : ℂ) := by
  rw [realPart_apply_coe, ← Complex.coe_smul, smul_apply, add_apply, inner_smul_right,
    inner_add_right, star_eq_adjoint, adjoint_inner_right, ← inner_conj_symm (T x) x,
    Complex.add_conj]
  push_cast
  ring

/-- Diagonal inner product of the imaginary part:
`\langle x, \mathcal{I}T x\rangle = \mathrm{Im}\langle x, T x\rangle`. -/
theorem inner_imaginaryPart_self (T : H →L[ℂ] H) (x : H) :
    ⟪x, (ℑ T : H →L[ℂ] H) x⟫_ℂ = ((⟪x, T x⟫_ℂ).im : ℂ) := by
  rw [imaginaryPart_apply_coe, ← Complex.coe_smul, smul_apply, smul_apply, sub_apply,
    inner_smul_right, inner_smul_right, inner_sub_right, star_eq_adjoint,
    adjoint_inner_right, ← inner_conj_symm (T x) x, Complex.sub_conj]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Real part of diagonal inner product of `\mathcal{R}T`. -/
theorem re_inner_realPart_self (T : H →L[ℂ] H) (x : H) :
    (⟪x, (ℜ T : H →L[ℂ] H) x⟫_ℂ).re = (⟪x, T x⟫_ℂ).re := by
  rw [inner_realPart_self, Complex.ofReal_re]

/-- Real part of diagonal inner product of `\mathcal{I}T`. -/
theorem re_inner_imaginaryPart_self (T : H →L[ℂ] H) (x : H) :
    (⟪x, (ℑ T : H →L[ℂ] H) x⟫_ℂ).re = (⟪x, T x⟫_ℂ).im := by
  rw [inner_imaginaryPart_self, Complex.ofReal_re]

/-- Polarization identity:
`|\langle x, T x\rangle|^2 = (\mathrm{Re}\langle x, \mathcal{R}T x\rangle)^2 +`
`(\mathrm{Re}\langle x, \mathcal{I}T x\rangle)^2`. -/
theorem norm_inner_self_sq_eq_realPart_sq_add_imaginaryPart_sq (T : H →L[ℂ] H) (x : H) :
    ‖⟪x, T x⟫_ℂ‖ ^ 2 =
      (⟪x, (ℜ T : H →L[ℂ] H) x⟫_ℂ).re ^ 2 + (⟪x, (ℑ T : H →L[ℂ] H) x⟫_ℂ).re ^ 2 := by
  rw [re_inner_realPart_self, re_inner_imaginaryPart_self, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, sq, sq]

/-- Introductory triangle bound `2\|\mathcal{R}T\| \le \|T\| + \|T^*\|`. -/
theorem two_mul_norm_realPart_le (T : H →L[ℂ] H) :
    2 * ‖(ℜ T : H →L[ℂ] H)‖ ≤ ‖T‖ + ‖T†‖ := by
  rw [PaperLib.ContinuousLinearMap.realPart_eq_half_add_adjoint, norm_smul,
    show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have htri : ‖T + T†‖ ≤ ‖T‖ + ‖T†‖ := norm_add_le T (T†)
  linarith

end RealImag

/-! ### Part B: Semi-Hyponormal and `(α, β)`-Normal Operators -/

section Classes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_smul_clm (c : ℂ) (T : H →L[ℂ] H) : (c • T)† = star c • T† := by
  rw [← star_eq_adjoint, star_smul, star_eq_adjoint]

private lemma adjoint_one_clm : (1 : H →L[ℂ] H)† = 1 :=
  (ContinuousLinearMap.isPositive_one (𝕜 := ℂ) (E := H)).isSelfAdjoint.adjoint_eq

/-- An operator `T ∈ B(H)` is semi-hyponormal if `|T^*| ≤ |T|`. -/
def SemiHyponormal (T : H →L[ℂ] H) : Prop :=
  (T†).modulus ≤ T.modulus

theorem semiHyponormal_iff (T : H →L[ℂ] H) :
    SemiHyponormal T ↔ (T†).modulus ≤ T.modulus := by
  unfold SemiHyponormal
  rfl

/-- Every normal operator is semi-hyponormal. -/
theorem semiHyponormal_of_isStarNormal {T : H →L[ℂ] H} (hT : IsStarNormal T) :
    SemiHyponormal T := by
  rw [semiHyponormal_iff]
  have heq : (T†).modulus = T.modulus := by
    rw [ContinuousLinearMap.eq_modulus_iff]
    refine ⟨(T†).isPositive_modulus, ?_⟩
    rw [ContinuousLinearMap.modulus_comp_modulus, adjoint_adjoint]
    exact ContinuousLinearMap.ext fun x ↦ by
      have hcomm : T† ∘L T = T ∘L T† := by
        simpa only [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint] using
          hT.star_comm_self.eq
      exact (DFunLike.congr_fun hcomm x).symm
  rw [heq]

theorem semiHyponormal_one : SemiHyponormal (1 : H →L[ℂ] H) :=
  semiHyponormal_of_isStarNormal inferInstance

/-- For `0 < α ≤ 1 ≤ β`, an operator `T ∈ B(H)` is `(α, β)`-normal if
`α^2 |T|^2 ≤ |T^*|^2 ≤ β^2 |T|^2`. -/
def AlphaBetaNormal (α β : ℝ) (T : H →L[ℂ] H) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 1 ≤ β ∧
    ((α ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2) ≤ (T†).modulus ^ 2 ∧
    (T†).modulus ^ 2 ≤ ((β ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2)

theorem alphaBetaNormal_iff (α β : ℝ) (T : H →L[ℂ] H) :
    AlphaBetaNormal α β T ↔
      0 < α ∧ α ≤ 1 ∧ 1 ≤ β ∧
        ((α ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2) ≤ (T†).modulus ^ 2 ∧
        (T†).modulus ^ 2 ≤ ((β ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2) := by
  unfold AlphaBetaNormal
  rfl

theorem AlphaBetaNormal.pos_left {α β : ℝ} {T : H →L[ℂ] H} (h : AlphaBetaNormal α β T) :
    0 < α := (alphaBetaNormal_iff α β T |>.mp h).1

theorem AlphaBetaNormal.nonneg_left {α β : ℝ} {T : H →L[ℂ] H} (h : AlphaBetaNormal α β T) :
    0 ≤ α := h.pos_left.le

theorem AlphaBetaNormal.le_one {α β : ℝ} {T : H →L[ℂ] H} (h : AlphaBetaNormal α β T) :
    α ≤ 1 := (alphaBetaNormal_iff α β T |>.mp h).2.1

theorem AlphaBetaNormal.one_le {α β : ℝ} {T : H →L[ℂ] H} (h : AlphaBetaNormal α β T) :
    1 ≤ β := (alphaBetaNormal_iff α β T |>.mp h).2.2.1

theorem AlphaBetaNormal.lower {α β : ℝ} {T : H →L[ℂ] H} (h : AlphaBetaNormal α β T) :
    ((α ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2) ≤ (T†).modulus ^ 2 :=
  (alphaBetaNormal_iff α β T |>.mp h).2.2.2.1

theorem AlphaBetaNormal.upper {α β : ℝ} {T : H →L[ℂ] H} (h : AlphaBetaNormal α β T) :
    (T†).modulus ^ 2 ≤ ((β ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2) :=
  (alphaBetaNormal_iff α β T |>.mp h).2.2.2.2

theorem alphaBetaNormal_one {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ1 : 1 ≤ β) :
    AlphaBetaNormal α β (1 : H →L[ℂ] H) := by
  have hmod1 : (1 : H →L[ℂ] H).modulus = 1 :=
    (ContinuousLinearMap.isPositive_one (𝕜 := ℂ) (E := H)).modulus_eq
  rw [alphaBetaNormal_iff]
  refine ⟨hα0, hα1, hβ1, ?_, ?_⟩
  · simp only [adjoint_one_clm, hmod1, one_pow]
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨?_, fun x ↦ ?_⟩
    · change (1 - ((α ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H))† = _
      rw [map_sub, adjoint_smul_clm, adjoint_one_clm, Complex.star_def, Complex.conj_ofReal]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      simp only [sub_apply, one_apply_eq_self, smul_apply, inner_sub_left,
        inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg]
      have hαsq : α ^ 2 ≤ 1 := by nlinarith
      have hnn : 0 ≤ (⟪x, x⟫_ℂ).re := by
        simpa [RCLike.re_to_complex] using inner_self_nonneg (𝕜 := ℂ) (x := x)
      nlinarith
  · simp only [adjoint_one_clm, hmod1, one_pow]
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨?_, fun x ↦ ?_⟩
    · change (((β ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) - 1)† = _
      rw [map_sub, adjoint_smul_clm, adjoint_one_clm, Complex.star_def, Complex.conj_ofReal]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
        inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg]
      have hβsq : 1 ≤ β ^ 2 := by nlinarith
      have hnn : 0 ≤ (⟪x, x⟫_ℂ).re := by
        simpa [RCLike.re_to_complex] using inner_self_nonneg (𝕜 := ℂ) (x := x)
      nlinarith

section RealAlgOrder

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

private lemma cfc_sqrt_smul_sq {c : ℝ} (hc : 0 ≤ c) (A : H →L[ℂ] H) (hA : 0 ≤ A) :
    CFC.sqrt (((c ^ 2 : ℝ) : ℂ) • (A ^ 2)) = (c : ℂ) • A := by
  have hmul : ((c : ℂ) • A) * ((c : ℂ) • A) = ((c ^ 2 : ℝ) : ℂ) • (A ^ 2) := by
    ext x
    simp only [ContinuousLinearMap.mul_def, comp_apply, smul_apply, map_smul, pow_two, smul_smul]
    congr 1
    push_cast
    ring
  have hpos : 0 ≤ (c : ℂ) • A :=
    nonneg_iff_isPositive.mpr
      ((nonneg_iff_isPositive.mp hA).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hc))
  have hA2 : 0 ≤ A ^ 2 := by
    rw [pow_two, ContinuousLinearMap.mul_def]
    have hA_sa : A† = A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint.adjoint_eq
    calc
      (0 : H →L[ℂ] H) ≤ A† ∘L A :=
        nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_adjoint_comp_self A)
      _ = A ∘L A := by rw [hA_sa]
  have hpos2 : 0 ≤ ((c ^ 2 : ℝ) : ℂ) • (A ^ 2) :=
    nonneg_iff_isPositive.mpr
      ((nonneg_iff_isPositive.mp hA2).smul_of_nonneg (RCLike.ofReal_nonneg.mpr (sq_nonneg c)))
  exact (CFC.sqrt_eq_iff (((c ^ 2 : ℝ) : ℂ) • (A ^ 2)) ((c : ℂ) • A) hpos2 hpos).mpr hmul

/-- Lower modulus inequality `α |T| ≤ |T^*|` for an `(α, β)`-normal operator, via operator
monotonicity of `√·`. -/
theorem AlphaBetaNormal.modulus_lower {α β : ℝ} {T : H →L[ℂ] H} (h : AlphaBetaNormal α β T) :
    (α : ℂ) • T.modulus ≤ (T†).modulus := by
  have h1 : CFC.sqrt (((α ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2)) ≤ CFC.sqrt ((T†).modulus ^ 2) :=
    CFC.sqrt_le_sqrt _ _ h.lower
  have h1sq : (T†).modulus ^ 2 = ((1 ^ 2 : ℝ) : ℂ) • ((T†).modulus ^ 2) := by
    simp
  rw [h1sq, cfc_sqrt_smul_sq h.nonneg_left T.modulus T.modulus_nonneg,
    cfc_sqrt_smul_sq zero_le_one (T†).modulus (T†).modulus_nonneg] at h1
  simpa using h1

/-- Upper modulus inequality `|T^*| ≤ β |T|` for an `(α, β)`-normal operator, via operator
monotonicity of `√·`. -/
theorem AlphaBetaNormal.modulus_upper {α β : ℝ} {T : H →L[ℂ] H} (h : AlphaBetaNormal α β T) :
    (T†).modulus ≤ (β : ℂ) • T.modulus := by
  have h1 : CFC.sqrt ((T†).modulus ^ 2) ≤ CFC.sqrt (((β ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2)) :=
    CFC.sqrt_le_sqrt _ _ h.upper
  have hβ0 : 0 ≤ β := le_trans zero_le_one h.one_le
  have h1sq : (T†).modulus ^ 2 = ((1 ^ 2 : ℝ) : ℂ) • ((T†).modulus ^ 2) := by
    simp
  rw [h1sq, cfc_sqrt_smul_sq hβ0 T.modulus T.modulus_nonneg,
    cfc_sqrt_smul_sq zero_le_one (T†).modulus (T†).modulus_nonneg] at h1
  simpa using h1

end RealAlgOrder

omit [CompleteSpace H] in
private lemma re_inner_le_of_le_clm {S T : H →L[ℂ] H} (h : S ≤ T) (x : H) :
    (⟪S x, x⟫_ℂ).re ≤ (⟪T x, x⟫_ℂ).re := by
  have hpos := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_left x
  simpa only [sub_apply, inner_sub_left, RCLike.re_to_complex, Complex.sub_re,
    sub_nonneg] using hpos

/-- `|T| ≤ α⁻¹ |T^*|` for an `(α, β)`-normal operator. -/
theorem AlphaBetaNormal.modulus_le_inv_smul {α β : ℝ} {T : H →L[ℂ] H}
    (h : AlphaBetaNormal α β T) :
    T.modulus ≤ (α⁻¹ : ℂ) • (T†).modulus := by
  have hα : 0 < α := h.pos_left
  have hlow := re_inner_le_of_le_clm h.modulus_lower
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun x ↦ ?_⟩
  · change ((α⁻¹ : ℂ) • (T†).modulus - T.modulus)† = _
    have hstar : star (α⁻¹ : ℂ) = (α⁻¹ : ℂ) := by simp
    rw [map_sub, adjoint_smul_clm, hstar, (T†).adjoint_modulus, T.adjoint_modulus]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    have hxx : (⟪((α : ℂ) • T.modulus) x, x⟫_ℂ).re ≤ (⟪(T†).modulus x, x⟫_ℂ).re := hlow x
    rw [smul_apply, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hxx
    have hdiv : (⟪T.modulus x, x⟫_ℂ).re ≤ α⁻¹ * (⟪(T†).modulus x, x⟫_ℂ).re := by
      calc
        (⟪T.modulus x, x⟫_ℂ).re = α⁻¹ * (α * (⟪T.modulus x, x⟫_ℂ).re) := by
          field_simp [hα.ne']
        _ ≤ α⁻¹ * (⟪(T†).modulus x, x⟫_ℂ).re := by gcongr
    rw [sub_apply, smul_apply, inner_sub_left, RCLike.re_to_complex, Complex.sub_re,
      inner_smul_left, ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith

/-- `|T|^2 ≤ α⁻² |T^*|^2` for an `(α, β)`-normal operator. -/
theorem AlphaBetaNormal.modulus_sq_le_inv_sq_smul {α β : ℝ} {T : H →L[ℂ] H}
    (h : AlphaBetaNormal α β T) :
    T.modulus ^ 2 ≤ ((α⁻¹ ^ 2 : ℝ) : ℂ) • ((T†).modulus ^ 2) := by
  have hα : 0 < α := h.pos_left
  have hlow := re_inner_le_of_le_clm h.lower
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  have hsa1 : IsSelfAdjoint (T.modulus ^ 2) := by
    change (T.modulus ∘L T.modulus)† = T.modulus ∘L T.modulus
    rw [adjoint_comp, T.adjoint_modulus]
  have hsa2 : IsSelfAdjoint ((T†).modulus ^ 2) := by
    change ((T†).modulus ∘L (T†).modulus)† = (T†).modulus ∘L (T†).modulus
    rw [adjoint_comp, (T†).adjoint_modulus]
  refine ⟨?_, fun x ↦ ?_⟩
  · change (((α⁻¹ ^ 2 : ℝ) : ℂ) • ((T†).modulus ^ 2) - T.modulus ^ 2)† = _
    rw [map_sub, adjoint_smul_clm, Complex.star_def, Complex.conj_ofReal,
      hsa2.adjoint_eq, hsa1.adjoint_eq]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    have hxx : (⟪(((α ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2)) x, x⟫_ℂ).re ≤
        (⟪((T†).modulus ^ 2) x, x⟫_ℂ).re := hlow x
    rw [smul_apply, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hxx
    have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
    have hdiv : (⟪(T.modulus ^ 2) x, x⟫_ℂ).re ≤
        (α⁻¹ ^ 2) * (⟪((T†).modulus ^ 2) x, x⟫_ℂ).re := by
      calc
        (⟪(T.modulus ^ 2) x, x⟫_ℂ).re
            = (α⁻¹ ^ 2) * (α ^ 2 * (⟪(T.modulus ^ 2) x, x⟫_ℂ).re) := by
          field_simp [hα2.ne']
        _ ≤ (α⁻¹ ^ 2) * (⟪((T†).modulus ^ 2) x, x⟫_ℂ).re := by gcongr
    rw [sub_apply, smul_apply, inner_sub_left, RCLike.re_to_complex, Complex.sub_re,
      inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith

end Classes

end Papers.arxiv_2212_06382

end
