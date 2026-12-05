module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Petitjean, "Chirality in Affine
   Spaces and in Spacetime", arXiv:2203.04066 (v1), https://arxiv.org/abs/2203.04066. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2203_04066.DirectIsometry
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.SpinorNorm
public import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.SpecialOrthogonal
import TauCeti.FieldTheory.SquareClassGroup.Real

/-!
# Direct and Indirect Isometries of Real Orthogonal Groups

Formalization of Theorem 4 and the reflection-based classification of
isometries in the orthogonal group $O(Q)$ of a finite-dimensional nondegenerate real quadratic
space $(V, Q)$ from Section 5 of Michel Petitjean,
*Chirality in Affine Spaces and in Spacetime* (`arXiv:2203.04066v1`).

## Main declarations

- `Papers.arxiv_2203_04066.negReflectionCount`: the number of supporting vectors with $Q(v_i) < 0$
  in a list of vectors.
- `Papers.arxiv_2203_04066.isDirect_reflectionOrthogonal_mul_of_same_sign`: the product of two
  reflections $\tau_u \tau_w$ whose supporting vectors have the same non-zero quadratic-form sign
  ($Q(u), Q(w) > 0$ or $Q(u), Q(w) < 0$) is a square (hence direct) in $O(Q)$.
- `Papers.arxiv_2203_04066.isIndirect_list_prod_reflectionOrthogonal_of_odd`: part (a) of
   — an odd product of reflections is indirect in $O(Q)$.
- `Papers.arxiv_2203_04066.isDirect_list_prod_reflectionOrthogonal_of_even_of_even_neg`: part (b)
  of  — an even product of reflections with an even number of negative-norm
  supporting vectors is direct in $O(Q)$.
- `Papers.arxiv_2203_04066.isIndirect_list_prod_reflectionOrthogonal_of_even_of_odd_neg`: part (c)
  of  — a product of reflections with an odd number of negative-norm
  supporting vectors is indirect in $O(Q)$.
- `Papers.arxiv_2203_04066.isDirect_orthogonalGroup_iff`: complete classification of any
  $g \in O(Q)$ as direct if and only if $\det(g) = 1$ and $\mathrm{orthogonalSpinorNorm}(g) = 1$.

## Source correspondence

- `main.tex`: , .

## Formalization Notes

None in .
-/

public section

open QuadraticMap TauCeti.QuadraticMap CliffordAlgebra TauCeti

namespace Papers.arxiv_2203_04066

section OrthogonalInvariants

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every direct element of `orthogonalGroup Q` (for nondegenerate `Q`) has determinant `1`. -/
theorem det_eq_one_of_isDirect_orthogonalGroup [FiniteDimensional ℝ V]
    {Q : QuadraticForm ℝ V} (hQ : Q.Nondegenerate) {g : orthogonalGroup Q}
    (hg : IsDirect (orthogonalGroup Q) g) :
    LinearEquiv.det (g : V ≃ₗ[ℝ] V) = 1 := by
  have hsep : Q.polarBilin.SeparatingLeft :=
    LinearMap.separatingLeft_iff_ker_eq_bot.mpr
      (by rw [← QuadraticMap.radical_eq_ker_polarBilin, hQ.radical_eq_bot])
  rw [isDirect_iff_exists_list_sq] at hg
  obtain ⟨l, rfl⟩ := hg
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, map_mul]
    rw [ih, mul_one, _root_.pow_two, Subgroup.coe_mul, map_mul]
    have hdet : LinearEquiv.det (a : V ≃ₗ[ℝ] V) = 1 ∨ LinearEquiv.det (a : V ≃ₗ[ℝ] V) = -1 := by
      have hsq : (LinearEquiv.det (a : V ≃ₗ[ℝ] V) : ℝ) ^ 2 = 1 := by
        have h1 := congrArg Units.val (orthogonalDet_sq hsep a)
        simpa [orthogonalDet_apply, _root_.pow_two] using h1
      rcases sq_eq_one_iff.mp hsq with h1 | hneg
      · exact Or.inl (Units.ext h1)
      · exact Or.inr (Units.ext hneg)
    rcases hdet with h1 | hneg
    · simp [h1]
    · simp [hneg]

/-- Every direct element of `orthogonalGroup Q` has trivial orthogonal spinor norm. -/
theorem orthogonalSpinorNorm_eq_one_of_isDirect [FiniteDimensional ℝ V]
    {Q : QuadraticForm ℝ V} (hQ : Q.Nondegenerate) {g : orthogonalGroup Q}
    (hg : IsDirect (orthogonalGroup Q) g) :
    orthogonalSpinorNorm Q hQ g = 1 := by
  rw [isDirect_iff_exists_list_sq] at hg
  obtain ⟨l, rfl⟩ := hg
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, map_mul]
    rw [ih, mul_one, _root_.pow_two, map_mul]
    rcases eq_one_or_eq_squareClassHom_neg_one (orthogonalSpinorNorm Q hQ a) with h1 | hneg
    · simp [h1]
    · rw [hneg, ← map_mul]
      have hunit : ((-1 : ℝˣ) * (-1 : ℝˣ)) = 1 := by ext; norm_num
      rw [hunit, map_one]

/-- No reflection is supported by a vector of null square (`Q v = 0` contradicts
`Invertible (Q v)`). -/
theorem quadraticForm_ne_zero_of_invertible (Q : QuadraticForm ℝ V) (v : V) [Invertible (Q v)] :
    Q v ≠ 0 :=
  isUnit_iff_ne_zero.mp (isUnit_of_invertible (Q v))

/-- A single reflection in `O(Q)` is always an indirect isometry ((a) for
length `1`). -/
theorem isIndirect_reflectionOrthogonal [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (hQ : Q.Nondegenerate) (v : V) [Invertible (Q v)] :
    IsIndirect (orthogonalGroup Q) (reflectionOrthogonal Q v) := by
  intro hdir
  have hdet := det_eq_one_of_isDirect_orthogonalGroup hQ hdir
  rw [coe_reflectionOrthogonal, det_reflection] at hdet
  have h1 : (-1 : ℝ) = (1 : ℝ) := congrArg Units.val hdet
  linarith

end OrthogonalInvariants

section SameSignReflectionPair

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private noncomputable def reflOf (Q : QuadraticForm ℝ V) (v : V) (hv : Q v ≠ 0) :
    orthogonalGroup Q :=
  let _ : Invertible (Q v) := (isUnit_iff_ne_zero.mpr hv).invertible
  reflectionOrthogonal Q v

private lemma reflOf_eq_reflectionOrthogonal (Q : QuadraticForm ℝ V) (v : V)
    (hv : Q v ≠ 0) [Invertible (Q v)] :
    reflOf Q v hv = reflectionOrthogonal Q v := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  simp only [reflOf, coe_reflectionOrthogonal, reflection_apply, invOf_eq_inv]

private lemma reflOf_apply (Q : QuadraticForm ℝ V) (v : V) (hv : Q v ≠ 0) (y : V) :
    ((reflOf Q v hv : orthogonalGroup Q) : V ≃ₗ[ℝ] V) y =
      y - ((Q v)⁻¹ * QuadraticMap.polar Q v y) • v := by
  simp only [reflOf, coe_reflectionOrthogonal, reflection_apply, invOf_eq_inv]

private lemma reflOf_smul_eq (Q : QuadraticForm ℝ V) (v : V) (hv : Q v ≠ 0)
    (r : ℝ) (hr : r ≠ 0) (hrv : Q (r • v) ≠ 0) :
    reflOf Q (r • v) hrv = reflOf Q v hv := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  simp only [reflOf_apply, QuadraticMap.map_smul, QuadraticMap.polar_smul_left,
    smul_eq_mul, smul_smul]
  have hc : ((r * r * Q v)⁻¹ * (r * QuadraticMap.polar (⇑Q) v y)) * r =
      (Q v)⁻¹ * QuadraticMap.polar (⇑Q) v y := by
    field_simp [hr, hv]
  rw [hc]

private lemma neg_orthogonalGroup_mem_iff (Q : QuadraticForm ℝ V) (g : V ≃ₗ[ℝ] V) :
    g ∈ orthogonalGroup (-Q) ↔ g ∈ orthogonalGroup Q := by
  simp only [mem_orthogonalGroup_iff, neg_apply, neg_inj]

private lemma neg_reflOf_apply (Q : QuadraticForm ℝ V) (v : V)
    (hv : Q v ≠ 0) (hnv : (-Q) v ≠ 0) (y : V) :
    ((reflOf (-Q) v hnv : orthogonalGroup (-Q)) : V ≃ₗ[ℝ] V) y =
      ((reflOf Q v hv : orthogonalGroup Q) : V ≃ₗ[ℝ] V) y := by
  have hpol : QuadraticMap.polar (⇑(-Q)) v y = -QuadraticMap.polar (⇑Q) v y := by
    simp [QuadraticMap.polar]; ring
  rw [reflOf_apply, reflOf_apply, neg_apply, hpol, inv_neg, neg_mul_neg]

private lemma quadraticForm_add_polar (Q : QuadraticForm ℝ V) (x y : V) :
    Q (x + y) = Q x + Q y + QuadraticMap.polar Q x y :=
  QuadraticMap.map_add Q x y

private lemma quadraticForm_sub_polar (Q : QuadraticForm ℝ V) (x y : V) :
    Q (x - y) = Q x + Q y - QuadraticMap.polar Q x y := by
  rw [sub_eq_add_neg, quadraticForm_add_polar, QuadraticMap.map_neg, QuadraticMap.polar_neg_right,
    sub_eq_add_neg]

private lemma polar_add_right_eq (Q : QuadraticForm ℝ V) (x y z : V) :
    QuadraticMap.polar Q x (y + z) = QuadraticMap.polar Q x y + QuadraticMap.polar Q x z := by
  rw [← QuadraticMap.polarBilin_apply_apply, map_add, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polarBilin_apply_apply]

private lemma polar_sub_right_eq (Q : QuadraticForm ℝ V) (x y z : V) :
    QuadraticMap.polar Q x (y - z) = QuadraticMap.polar Q x y - QuadraticMap.polar Q x z := by
  rw [← QuadraticMap.polarBilin_apply_apply, map_sub, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polarBilin_apply_apply]

private lemma polar_smul_right_eq (Q : QuadraticForm ℝ V) (r : ℝ) (x y : V) :
    QuadraticMap.polar Q x (r • y) = r * QuadraticMap.polar Q x y := by
  rw [← QuadraticMap.polarBilin_apply_apply, map_smul, QuadraticMap.polarBilin_apply_apply,
    smul_eq_mul]

private lemma sq_reflection_transvection_case (Q : QuadraticForm ℝ V) (u n : V)
    (hQu : Q u ≠ 0) (hQn : Q n = 0) (hun : QuadraticMap.polar Q u n = 0) :
    have hQ1 : Q (u - n) ≠ 0 := by
      have h1 : Q (u - n) = Q u := by rw [quadraticForm_sub_polar, hQn, hun]; ring
      exact h1 ▸ hQu
    have hQ2 : Q (u - (2 : ℝ)⁻¹ • n) ≠ 0 := by
      have h2 : Q (u - (2 : ℝ)⁻¹ • n) = Q u := by
        rw [quadraticForm_sub_polar, QuadraticMap.map_smul, hQn, QuadraticMap.polar_smul_right,
          hun]
        ring
      exact h2 ▸ hQu
    (reflOf Q u hQu * reflOf Q (u - (2 : ℝ)⁻¹ • n) hQ2) ^ 2 =
      reflOf Q u hQu * reflOf Q (u - n) hQ1 := by
  have hQ1_eq : Q (u - n) = Q u := by rw [quadraticForm_sub_polar, hQn, hun]; ring
  have hQ2_eq : Q (u - (2 : ℝ)⁻¹ • n) = Q u := by
    rw [quadraticForm_sub_polar, QuadraticMap.map_smul, hQn, QuadraticMap.polar_smul_right, hun]
    ring
  have hQ1 : Q (u - n) ≠ 0 := hQ1_eq ▸ hQu
  have hQ2 : Q (u - (2 : ℝ)⁻¹ • n) ≠ 0 := hQ2_eq ▸ hQu
  have hnn : QuadraticMap.polar Q n n = 0 := by
    rw [QuadraticMap.polar_self, hQn, nsmul_zero]
  have hnu : QuadraticMap.polar Q n u = 0 := by
    rw [QuadraticMap.polar_comm, hun]
  have huu : QuadraticMap.polar Q u u = 2 * Q u := by
    rw [QuadraticMap.polar_self, two_nsmul]; ring
  have step_half (y : V) :
      ((reflOf Q u hQu : orthogonalGroup Q) : V ≃ₗ[ℝ] V)
          (((reflOf Q (u - (2 : ℝ)⁻¹ • n) hQ2 : orthogonalGroup Q) : V ≃ₗ[ℝ] V) y) =
        y - ((Q u)⁻¹ * QuadraticMap.polar Q n y) • ((2 : ℝ)⁻¹ • u) +
          ((Q u)⁻¹ * (QuadraticMap.polar Q u y - (2 : ℝ)⁻¹ * QuadraticMap.polar Q n y)) •
            ((2 : ℝ)⁻¹ • n) := by
    rw [reflOf_apply, reflOf_apply, hQ2_eq]
    simp only [QuadraticMap.polar_sub_left, QuadraticMap.polar_smul_left, polar_sub_right_eq,
      polar_smul_right_eq, smul_eq_mul, hun, huu, mul_zero, sub_zero]
    have h1 : (Q u)⁻¹ * (QuadraticMap.polar (⇑Q) u y -
        (Q u)⁻¹ * (QuadraticMap.polar (⇑Q) u y - 2⁻¹ * QuadraticMap.polar (⇑Q) n y) *
          (2 * Q u)) =
        (Q u)⁻¹ * (QuadraticMap.polar (⇑Q) n y - QuadraticMap.polar (⇑Q) u y) := by
      field_simp [hQu]; ring
    rw [h1]
    module
  have step_full (y : V) :
      ((reflOf Q u hQu : orthogonalGroup Q) : V ≃ₗ[ℝ] V)
          (((reflOf Q (u - n) hQ1 : orthogonalGroup Q) : V ≃ₗ[ℝ] V) y) =
        y - ((Q u)⁻¹ * QuadraticMap.polar Q n y) • u +
          ((Q u)⁻¹ * (QuadraticMap.polar Q u y - QuadraticMap.polar Q n y)) • n := by
    rw [reflOf_apply, reflOf_apply, hQ1_eq]
    simp only [QuadraticMap.polar_sub_left, polar_sub_right_eq, polar_smul_right_eq, hun, huu,
      sub_zero]
    have h1 : (Q u)⁻¹ * (QuadraticMap.polar (⇑Q) u y -
        (Q u)⁻¹ * (QuadraticMap.polar (⇑Q) u y - QuadraticMap.polar (⇑Q) n y) * (2 * Q u)) =
        (Q u)⁻¹ * (2 * QuadraticMap.polar (⇑Q) n y - QuadraticMap.polar (⇑Q) u y) := by
      field_simp [hQu]; ring
    rw [h1]
    module
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  simp only [_root_.pow_two, Subgroup.coe_mul, mul_apply_eq_comp]
  rw [step_half, step_half, step_full]
  simp only [polar_add_right_eq, polar_sub_right_eq, polar_smul_right_eq, hun, hnn, hnu, huu]
  have hsq_coeff : (Q u)⁻¹ * ((2 : ℝ)⁻¹ * (2 * Q u)) = 1 := by field_simp [hQu]
  calc
    y - ((Q u)⁻¹ * QuadraticMap.polar Q n y) • ((2 : ℝ)⁻¹ • u) +
        ((Q u)⁻¹ * (QuadraticMap.polar Q u y - (2 : ℝ)⁻¹ * QuadraticMap.polar Q n y)) •
          ((2 : ℝ)⁻¹ • n) -
        ((Q u)⁻¹ * (QuadraticMap.polar Q n y -
          (Q u)⁻¹ * QuadraticMap.polar Q n y * ((2 : ℝ)⁻¹ * 0) +
          (Q u)⁻¹ * (QuadraticMap.polar Q u y - (2 : ℝ)⁻¹ * QuadraticMap.polar Q n y) *
            ((2 : ℝ)⁻¹ * 0))) • ((2 : ℝ)⁻¹ • u) +
        ((Q u)⁻¹ * (QuadraticMap.polar Q u y -
          (Q u)⁻¹ * QuadraticMap.polar Q n y * ((2 : ℝ)⁻¹ * (2 * Q u)) +
          (Q u)⁻¹ * (QuadraticMap.polar Q u y - (2 : ℝ)⁻¹ * QuadraticMap.polar Q n y) *
            ((2 : ℝ)⁻¹ * 0) -
          (2 : ℝ)⁻¹ * (QuadraticMap.polar Q n y -
            (Q u)⁻¹ * QuadraticMap.polar Q n y * ((2 : ℝ)⁻¹ * 0) +
            (Q u)⁻¹ * (QuadraticMap.polar Q u y - (2 : ℝ)⁻¹ * QuadraticMap.polar Q n y) *
              ((2 : ℝ)⁻¹ * 0)))) • ((2 : ℝ)⁻¹ • n)
      = y - ((Q u)⁻¹ * QuadraticMap.polar Q n y) • ((2 : ℝ)⁻¹ • u) +
          ((Q u)⁻¹ * (QuadraticMap.polar Q u y - (2 : ℝ)⁻¹ * QuadraticMap.polar Q n y)) •
            ((2 : ℝ)⁻¹ • n) -
          ((Q u)⁻¹ * QuadraticMap.polar Q n y) • ((2 : ℝ)⁻¹ • u) +
          ((Q u)⁻¹ * (QuadraticMap.polar Q u y -
            ((Q u)⁻¹ * ((2 : ℝ)⁻¹ * (2 * Q u))) * QuadraticMap.polar Q n y -
            (2 : ℝ)⁻¹ * QuadraticMap.polar Q n y)) • ((2 : ℝ)⁻¹ • n) := by
          congr 1
          · congr 1
            congr 1
            ring
          · congr 1
            ring
    _ = y - ((Q u)⁻¹ * QuadraticMap.polar Q n y) • u +
          ((Q u)⁻¹ * (QuadraticMap.polar Q u y - QuadraticMap.polar Q n y)) • n := by
          rw [hsq_coeff]
          module

private lemma reflection_pair_ortho_basis (Q : QuadraticForm ℝ V) (e₁ e₂ : V) (α₁ α₂ : ℝ)
    (he₁ : Q e₁ = 1) (he₁₂ : QuadraticMap.polar Q e₁ e₂ = 0)
    (hw : Q (α₁ • e₁ + α₂ • e₂) ≠ 0) (y : V) :
    ((reflOf Q e₁ (he₁ ▸ one_ne_zero) : orthogonalGroup Q) : V ≃ₗ[ℝ] V)
        (((reflOf Q (α₁ • e₁ + α₂ • e₂) hw : orthogonalGroup Q) : V ≃ₗ[ℝ] V) y) =
      y + (((Q (α₁ • e₁ + α₂ • e₂))⁻¹ * (α₁ * QuadraticMap.polar Q e₁ y +
          α₂ * QuadraticMap.polar Q e₂ y) * α₁) - QuadraticMap.polar Q e₁ y) • e₁ -
        ((Q (α₁ • e₁ + α₂ • e₂))⁻¹ * (α₁ * QuadraticMap.polar Q e₁ y +
          α₂ * QuadraticMap.polar Q e₂ y) * α₂) • e₂ := by
  have huu : QuadraticMap.polar Q e₁ e₁ = 2 := by
    rw [QuadraticMap.polar_self, he₁, two_nsmul]; norm_num
  rw [reflOf_apply, reflOf_apply, he₁, inv_one]
  simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, polar_sub_right_eq,
    polar_add_right_eq, polar_smul_right_eq, smul_eq_mul, huu, he₁₂]
  module

/-- Two-dimensional orthonormal rotation map on `V` defined via two orthogonal unit vectors
`e₁, e₂` with `Q e₁ = 1, Q e₂ = 1, polar Q e₁ e₂ = 0`. -/
private noncomputable def planeRotLinear (Q : QuadraticForm ℝ V) (e₁ e₂ : V) (α : ℝ) :
    V →ₗ[ℝ] V where
  toFun y :=
    let p₁ := (2 : ℝ)⁻¹ * QuadraticMap.polar Q e₁ y
    let p₂ := (2 : ℝ)⁻¹ * QuadraticMap.polar Q e₂ y
    y + ((Real.cos α - 1) * p₁ - Real.sin α * p₂) • e₁ +
      (Real.sin α * p₁ + (Real.cos α - 1) * p₂) • e₂
  map_add' x y := by
    simp only [polar_add_right_eq]
    module
  map_smul' r x := by
    simp only [polar_smul_right_eq, RingHom.id_apply]
    module

private lemma planeRotLinear_zero (Q : QuadraticForm ℝ V) (e₁ e₂ : V) :
    planeRotLinear Q e₁ e₂ 0 = LinearMap.id := by
  ext y
  simp [planeRotLinear]

private lemma planeRotLinear_comp (Q : QuadraticForm ℝ V) (e₁ e₂ : V)
    (he₁ : Q e₁ = 1) (he₂ : Q e₂ = 1) (he₁₂ : QuadraticMap.polar Q e₁ e₂ = 0)
    (α β : ℝ) :
    (planeRotLinear Q e₁ e₂ α).comp (planeRotLinear Q e₁ e₂ β) =
      planeRotLinear Q e₁ e₂ (α + β) := by
  have he₂₁ : QuadraticMap.polar Q e₂ e₁ = 0 := by rw [QuadraticMap.polar_comm, he₁₂]
  have hp₁₁ : QuadraticMap.polar Q e₁ e₁ = 2 := by
    rw [QuadraticMap.polar_self, he₁, two_nsmul]; norm_num
  have hp₂₂ : QuadraticMap.polar Q e₂ e₂ = 2 := by
    rw [QuadraticMap.polar_self, he₂, two_nsmul]; norm_num
  ext y
  simp only [LinearMap.comp_apply, planeRotLinear, LinearMap.coe_mk, AddHom.coe_mk,
    polar_add_right_eq, polar_smul_right_eq, he₁₂, he₂₁, hp₁₁, hp₂₂, Real.cos_add, Real.sin_add]
  module

private noncomputable def planeRotOrthogonal (Q : QuadraticForm ℝ V) (e₁ e₂ : V)
    (he₁ : Q e₁ = 1) (he₂ : Q e₂ = 1) (he₁₂ : QuadraticMap.polar Q e₁ e₂ = 0)
    (α : ℝ) : orthogonalGroup Q :=
  let f : V ≃ₗ[ℝ] V :=
    { planeRotLinear Q e₁ e₂ α with
      invFun := planeRotLinear Q e₁ e₂ (-α)
      left_inv := fun y ↦ by
        have h := DFunLike.congr_fun
          (planeRotLinear_comp Q e₁ e₂ he₁ he₂ he₁₂ (-α) α) y
        rw [neg_add_cancel, planeRotLinear_zero] at h
        exact h
      right_inv := fun y ↦ by
        have h := DFunLike.congr_fun
          (planeRotLinear_comp Q e₁ e₂ he₁ he₂ he₁₂ α (-α)) y
        rw [add_neg_cancel, planeRotLinear_zero] at h
        exact h }
  ⟨f, mem_orthogonalGroup_iff.mpr fun y ↦ by
    have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    change Q (planeRotLinear Q e₁ e₂ α y) = Q y
    dsimp only [planeRotLinear, LinearMap.coe_mk, AddHom.coe_mk]
    set p₁ := (2 : ℝ)⁻¹ * QuadraticMap.polar Q e₁ y
    set p₂ := (2 : ℝ)⁻¹ * QuadraticMap.polar Q e₂ y
    set c₁ := (Real.cos α - 1) * p₁ - Real.sin α * p₂
    set c₂ := Real.sin α * p₁ + (Real.cos α - 1) * p₂
    rw [quadraticForm_add_polar, quadraticForm_add_polar, QuadraticMap.map_smul,
      QuadraticMap.map_smul, he₁, he₂, polar_smul_right_eq, polar_smul_right_eq,
      QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, he₁₂,
      QuadraticMap.polar_comm (⇑Q) y e₁, QuadraticMap.polar_comm (⇑Q) y e₂]
    have hp1 : QuadraticMap.polar Q e₁ y = 2 * p₁ := by dsimp [p₁]; ring
    have hp2 : QuadraticMap.polar Q e₂ y = 2 * p₂ := by dsimp [p₂]; ring
    rw [hp1, hp2]
    dsimp only [c₁, c₂, smul_eq_mul]
    linear_combination (p₁ ^ 2 + p₂ ^ 2) * hsc⟩

private lemma planeRotOrthogonal_sq (Q : QuadraticForm ℝ V) (e₁ e₂ : V)
    (he₁ : Q e₁ = 1) (he₂ : Q e₂ = 1) (he₁₂ : QuadraticMap.polar Q e₁ e₂ = 0) (α : ℝ) :
    (planeRotOrthogonal Q e₁ e₂ he₁ he₂ he₁₂ α) ^ 2 =
      planeRotOrthogonal Q e₁ e₂ he₁ he₂ he₁₂ (2 * α) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  have h := DFunLike.congr_fun (planeRotLinear_comp Q e₁ e₂ he₁ he₂ he₁₂ α α) y
  rw [← two_mul] at h
  simpa [_root_.pow_two, planeRotOrthogonal] using h

/-- Two-dimensional hyperbolic boost map on `V` defined via two orthogonal unit vectors
`ep, em` with `Q ep = 1, Q em = -1, polar Q ep em = 0`. -/
private noncomputable def planeBoostLinear (Q : QuadraticForm ℝ V) (ep em : V) (η : ℝ) :
    V →ₗ[ℝ] V where
  toFun y :=
    let p₁ := (2 : ℝ)⁻¹ * QuadraticMap.polar Q ep y
    let p₂ := -(2 : ℝ)⁻¹ * QuadraticMap.polar Q em y
    y + ((Real.cosh η - 1) * p₁ + Real.sinh η * p₂) • ep +
      (Real.sinh η * p₁ + (Real.cosh η - 1) * p₂) • em
  map_add' x y := by
    simp only [polar_add_right_eq]
    module
  map_smul' r x := by
    simp only [polar_smul_right_eq, RingHom.id_apply]
    module

private lemma planeBoostLinear_zero (Q : QuadraticForm ℝ V) (ep em : V) :
    planeBoostLinear Q ep em 0 = LinearMap.id := by
  ext y
  simp [planeBoostLinear]

private lemma planeBoostLinear_comp (Q : QuadraticForm ℝ V) (ep em : V)
    (he₁ : Q ep = 1) (he₂ : Q em = -1) (he₁₂ : QuadraticMap.polar Q ep em = 0)
    (η ζ : ℝ) :
    (planeBoostLinear Q ep em η).comp (planeBoostLinear Q ep em ζ) =
      planeBoostLinear Q ep em (η + ζ) := by
  have he₂₁ : QuadraticMap.polar Q em ep = 0 := by rw [QuadraticMap.polar_comm, he₁₂]
  have hp₁₁ : QuadraticMap.polar Q ep ep = 2 := by
    rw [QuadraticMap.polar_self, he₁, two_nsmul]; norm_num
  have hp₂₂ : QuadraticMap.polar Q em em = -2 := by
    rw [QuadraticMap.polar_self, he₂, two_nsmul]; norm_num
  ext y
  simp only [LinearMap.comp_apply, planeBoostLinear, LinearMap.coe_mk, AddHom.coe_mk,
    polar_add_right_eq, polar_smul_right_eq, he₁₂, he₂₁, hp₁₁, hp₂₂, Real.cosh_add, Real.sinh_add]
  module

private noncomputable def planeBoostOrthogonal (Q : QuadraticForm ℝ V) (ep em : V)
    (he₁ : Q ep = 1) (he₂ : Q em = -1) (he₁₂ : QuadraticMap.polar Q ep em = 0)
    (η : ℝ) : orthogonalGroup Q :=
  let f : V ≃ₗ[ℝ] V :=
    { planeBoostLinear Q ep em η with
      invFun := planeBoostLinear Q ep em (-η)
      left_inv := fun y ↦ by
        have h := DFunLike.congr_fun
          (planeBoostLinear_comp Q ep em he₁ he₂ he₁₂ (-η) η) y
        rw [neg_add_cancel, planeBoostLinear_zero] at h
        exact h
      right_inv := fun y ↦ by
        have h := DFunLike.congr_fun
          (planeBoostLinear_comp Q ep em he₁ he₂ he₁₂ η (-η)) y
        rw [add_neg_cancel, planeBoostLinear_zero] at h
        exact h }
  ⟨f, mem_orthogonalGroup_iff.mpr fun y ↦ by
    have hch : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
    change Q (planeBoostLinear Q ep em η y) = Q y
    dsimp only [planeBoostLinear, LinearMap.coe_mk, AddHom.coe_mk]
    set p₁ := (2 : ℝ)⁻¹ * QuadraticMap.polar Q ep y
    set p₂ := -(2 : ℝ)⁻¹ * QuadraticMap.polar Q em y
    set c₁ := (Real.cosh η - 1) * p₁ + Real.sinh η * p₂
    set c₂ := Real.sinh η * p₁ + (Real.cosh η - 1) * p₂
    rw [quadraticForm_add_polar, quadraticForm_add_polar, QuadraticMap.map_smul,
      QuadraticMap.map_smul, he₁, he₂, polar_smul_right_eq, polar_smul_right_eq,
      QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, he₁₂,
      QuadraticMap.polar_comm (⇑Q) y ep, QuadraticMap.polar_comm (⇑Q) y em]
    have hp1 : QuadraticMap.polar Q ep y = 2 * p₁ := by dsimp [p₁]; ring
    have hp2 : QuadraticMap.polar Q em y = -2 * p₂ := by dsimp [p₂]; ring
    rw [hp1, hp2]
    dsimp only [c₁, c₂, smul_eq_mul]
    linear_combination (p₁ ^ 2 - p₂ ^ 2) * hch⟩

private lemma planeBoostOrthogonal_sq (Q : QuadraticForm ℝ V) (ep em : V)
    (he₁ : Q ep = 1) (he₂ : Q em = -1) (he₁₂ : QuadraticMap.polar Q ep em = 0) (η : ℝ) :
    (planeBoostOrthogonal Q ep em he₁ he₂ he₁₂ η) ^ 2 =
      planeBoostOrthogonal Q ep em he₁ he₂ he₁₂ (2 * η) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  have h := DFunLike.congr_fun (planeBoostLinear_comp Q ep em he₁ he₂ he₁₂ η η) y
  rw [← two_mul] at h
  simpa [_root_.pow_two, planeBoostOrthogonal] using h

private lemma exists_cos_sin_of_sq_add_sq_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ α : ℝ, Real.cos α = x ∧ Real.sin α = y := by
  have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x]
  have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x]
  have hsin : Real.sin (Real.arcsin y) = y := Real.sin_arcsin hy1 hy2
  have hcos_sq : Real.cos (Real.arcsin y) ^ 2 = x ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (Real.arcsin y)
    rw [hsin] at hsc
    linear_combination hsc - h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcos_sq with hc | hc
  · exact ⟨Real.arcsin y, hc, hsin⟩
  · refine ⟨Real.pi - Real.arcsin y, ?_, ?_⟩
    · rw [Real.cos_pi_sub, hc, neg_neg]
    · rw [Real.sin_pi_sub, hsin]

private lemma exists_cosh_sinh_of_sq_sub_sq_eq_one {x y : ℝ} (hx : 1 ≤ x)
    (h : x ^ 2 - y ^ 2 = 1) :
    ∃ η : ℝ, Real.cosh η = x ∧ Real.sinh η = y := by
  have hpos : 0 < x + y := by nlinarith
  have hprod : (x + y) * (x - y) = 1 := by linear_combination h
  have hinv : (x + y)⁻¹ = x - y := inv_eq_of_mul_eq_one_right hprod
  refine ⟨Real.log (x + y), ?_, ?_⟩
  · rw [Real.cosh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
    ring
  · rw [Real.sinh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
    ring

private lemma exists_sq_eq_reflOf_mul_of_pos (Q : QuadraticForm ℝ V) (u w : V)
    (hu : 0 < Q u) (hw : 0 < Q w) :
    ∃ h : orthogonalGroup Q,
      h ^ 2 = reflOf Q u hu.ne' * reflOf Q w hw.ne' ∧
      ((∃ k : orthogonalGroup Q, h = k ^ 2) ∨
        ∃ x y : V, ∃ hx : Q x ≠ 0, ∃ hy : Q y ≠ 0,
          h = reflOf Q x hx * reflOf Q y hy) := by
  set a : ℝ := Q u
  set b : ℝ := Q w
  set c : ℝ := (2 : ℝ)⁻¹ * QuadraticMap.polar Q u w
  set Δ : ℝ := a * b - c ^ 2
  have ha_ne : a ≠ 0 := hu.ne'
  have hb_ne : b ≠ 0 := hw.ne'
  have hc_polar : QuadraticMap.polar Q u w = 2 * c := by dsimp [c]; ring
  have hwu_polar : QuadraticMap.polar Q w u = 2 * c := by
    rw [QuadraticMap.polar_comm, hc_polar]
  rcases lt_trichotomy Δ 0 with hΔ_neg | hΔ_zero | hΔ_pos
  · -- Case 1: Δ < 0 (indefinite 2-plane of signature (1, 1); hyperbolic boost)
    set D : ℝ := -Δ
    have hD : 0 < D := neg_pos.mpr hΔ_neg
    have haD : 0 < a * D := mul_pos hu hD
    set s₁ : ℝ := Real.sqrt a
    set s₂ : ℝ := Real.sqrt (a * D)
    have hs₁_sq : s₁ ^ 2 = a := Real.sq_sqrt hu.le
    have hs₂_sq : s₂ ^ 2 = a * D := Real.sq_sqrt haD.le
    have hs₁_ne : s₁ ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    have hs₂_ne : s₂ ≠ 0 := (Real.sqrt_pos.mpr haD).ne'
    set ep : V := s₁⁻¹ • u
    set em : V := s₂⁻¹ • (a • w - c • u)
    have hep : Q ep = 1 := by
      dsimp only [ep]
      rw [QuadraticMap.map_smul, smul_eq_mul]
      have hsq : s₁⁻¹ * s₁⁻¹ = a⁻¹ := by rw [← _root_.sq, inv_pow, hs₁_sq]
      change (s₁⁻¹ * s₁⁻¹) * a = 1
      rw [hsq, inv_mul_cancel₀ ha_ne]
    have hem : Q em = -1 := by
      dsimp only [em]
      rw [QuadraticMap.map_smul, smul_eq_mul, quadraticForm_sub_polar, QuadraticMap.map_smul,
        QuadraticMap.map_smul, QuadraticMap.polar_smul_left, polar_smul_right_eq, hwu_polar]
      have hsq : s₂⁻¹ * s₂⁻¹ = (a * D)⁻¹ := by rw [← _root_.sq, inv_pow, hs₂_sq]
      change (s₂⁻¹ * s₂⁻¹) * (a * a * b + c * c * a - a * (c * (2 * c))) = -1
      have hnum : a * a * b + c * c * a - a * (c * (2 * c)) = -(a * D) := by
        dsimp [D, Δ]; ring
      rw [hsq, hnum, mul_neg, inv_mul_cancel₀ haD.ne']
    have hepm : QuadraticMap.polar Q ep em = 0 := by
      dsimp only [ep, em]
      rw [QuadraticMap.polar_smul_left, polar_smul_right_eq, polar_sub_right_eq,
        polar_smul_right_eq, polar_smul_right_eq, hc_polar, QuadraticMap.polar_self, two_nsmul]
      change s₁⁻¹ * (s₂⁻¹ * (a * (2 * c) - c * (a + a))) = 0
      ring
    have hu_eq : u = s₁ • ep := by
      dsimp only [ep]; rw [smul_smul, mul_inv_cancel₀ hs₁_ne, one_smul]
    set α₁ : ℝ := c * s₁⁻¹
    set α₂ : ℝ := s₂ * a⁻¹
    have hw_eq : w = α₁ • ep + α₂ • em := by
      dsimp only [α₁, α₂, ep, em]
      rw [smul_smul, smul_smul, smul_sub, smul_smul, smul_smul]
      have h1 : c * s₁⁻¹ * s₁⁻¹ = c * a⁻¹ := by
        rw [mul_assoc, ← _root_.sq, inv_pow, hs₁_sq]
      have h2 : s₂ * a⁻¹ * s₂⁻¹ * a = 1 := by
        calc
          s₂ * a⁻¹ * s₂⁻¹ * a = (s₂ * s₂⁻¹) * (a⁻¹ * a) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hs₂_ne, inv_mul_cancel₀ ha_ne, mul_one]
      have h3 : s₂ * a⁻¹ * s₂⁻¹ * c = c * a⁻¹ := by
        calc
          s₂ * a⁻¹ * s₂⁻¹ * c = (s₂ * s₂⁻¹) * (c * a⁻¹) := by ring
          _ = c * a⁻¹ := by rw [mul_inv_cancel₀ hs₂_ne, one_mul]
      rw [h1, h2, h3]
      module
    have hQw' : Q (α₁ • ep + α₂ • em) = b := by rw [← hw_eq]
    have hch_ge : 1 ≤ (2 * c ^ 2) / (a * b) - 1 := by
      have hab : 0 < a * b := mul_pos hu hw
      rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hab]
      dsimp [D, Δ] at hD
      linarith
    have hch_sh : ((2 * c ^ 2) / (a * b) - 1) ^ 2 - (-(2 * c * Real.sqrt D) / (a * b)) ^ 2 = 1 := by
      have hab_ne : a * b ≠ 0 := mul_ne_zero ha_ne hb_ne
      have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
      have hD_eq : D = c ^ 2 - a * b := by dsimp [D, Δ]; ring
      field_simp [hab_ne]
      nlinarith [hsqD, hD_eq]
    obtain ⟨η, hcosh, hsinh⟩ := exists_cosh_sinh_of_sq_sub_sq_eq_one hch_ge hch_sh
    refine ⟨planeBoostOrthogonal Q ep em hep hem hepm ((2 : ℝ)⁻¹ * η), ?_,
      Or.inl ⟨planeBoostOrthogonal Q ep em hep hem hepm ((4 : ℝ)⁻¹ * η), by
        rw [planeBoostOrthogonal_sq]; congr 1; ring⟩⟩
    rw [planeBoostOrthogonal_sq]
    have h2η : 2 * ((2 : ℝ)⁻¹ * η) = η := by ring
    rw [h2η]
    have hru : reflOf Q u (ne_of_gt hu) = reflOf Q ep (hep ▸ one_ne_zero) := by
      have hsmul := reflOf_smul_eq Q ep (hep ▸ one_ne_zero) s₁ hs₁_ne (hu_eq ▸ ne_of_gt hu)
      simpa only [← hu_eq] using hsmul
    have hrw : reflOf Q w (ne_of_gt hw) = reflOf Q (α₁ • ep + α₂ • em) (hQw' ▸ hb_ne) := by
      congr 1
    rw [hru, hrw]
    apply Subtype.ext
    apply LinearEquiv.ext
    intro y
    simp only [Subgroup.coe_mul, mul_apply_eq_comp]
    change planeBoostLinear Q ep em η y =
      ((reflOf Q ep (hep ▸ one_ne_zero) : orthogonalGroup Q) : V ≃ₗ[ℝ] V)
        (((reflOf Q (α₁ • ep + α₂ • em) (hQw' ▸ hb_ne) : orthogonalGroup Q) : V ≃ₗ[ℝ] V) y)
    rw [reflection_pair_ortho_basis Q ep em α₁ α₂ hep hepm (hQw' ▸ hb_ne) y, hQw']
    dsimp only [planeBoostLinear, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hcosh, hsinh]
    have hD_eq : D = c ^ 2 - a * b := by dsimp [D, Δ]; ring
    have hα₁_sq : α₁ ^ 2 = c ^ 2 * a⁻¹ := by dsimp [α₁]; rw [mul_pow, inv_pow, hs₁_sq]
    have hα₂_sq : α₂ ^ 2 = D * a⁻¹ := by
      dsimp [α₂]; rw [mul_pow, inv_pow, hs₂_sq]; field_simp [ha_ne]
    have hα₁₂ : α₁ * α₂ = c * Real.sqrt D * a⁻¹ := by
      have hsq : (s₁⁻¹ * s₂) ^ 2 = D := by
        rw [mul_pow, inv_pow, hs₁_sq, hs₂_sq]; field_simp [ha_ne]
      have hpos : 0 ≤ s₁⁻¹ * s₂ :=
        mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      have heq : s₁⁻¹ * s₂ = Real.sqrt D := by rw [← Real.sqrt_sq hpos, hsq]
      dsimp [α₁, α₂]
      calc
        c * s₁⁻¹ * (s₂ * a⁻¹) = c * (s₁⁻¹ * s₂) * a⁻¹ := by ring
        _ = c * Real.sqrt D * a⁻¹ := by rw [heq]
    set q₁ := QuadraticMap.polar Q ep y
    set q₂ := QuadraticMap.polar Q em y
    have hc1 : ((2 * c ^ 2) / (a * b) - 1 - 1) * ((2 : ℝ)⁻¹ * q₁) +
        (-(2 * c * Real.sqrt D) / (a * b)) * (-(2 : ℝ)⁻¹ * q₂) =
        b⁻¹ * (α₁ * q₁ + α₂ * q₂) * α₁ - q₁ := by
      calc
        ((2 * c ^ 2) / (a * b) - 1 - 1) * ((2 : ℝ)⁻¹ * q₁) +
            (-(2 * c * Real.sqrt D) / (a * b)) * (-(2 : ℝ)⁻¹ * q₂)
          = (c ^ 2 * a⁻¹ * b⁻¹ - 1) * q₁ + (c * Real.sqrt D * a⁻¹ * b⁻¹) * q₂ := by
            field_simp [ha_ne, hb_ne]; ring
        _ = (α₁ ^ 2 * b⁻¹ - 1) * q₁ + (α₁ * α₂ * b⁻¹) * q₂ := by rw [hα₁_sq, hα₁₂]
        _ = b⁻¹ * (α₁ * q₁ + α₂ * q₂) * α₁ - q₁ := by ring
    have hc2 : (-(2 * c * Real.sqrt D) / (a * b)) * ((2 : ℝ)⁻¹ * q₁) +
        ((2 * c ^ 2) / (a * b) - 1 - 1) * (-(2 : ℝ)⁻¹ * q₂) =
        -(b⁻¹ * (α₁ * q₁ + α₂ * q₂) * α₂) := by
      calc
        (-(2 * c * Real.sqrt D) / (a * b)) * ((2 : ℝ)⁻¹ * q₁) +
            ((2 * c ^ 2) / (a * b) - 1 - 1) * (-(2 : ℝ)⁻¹ * q₂)
          = -(c * Real.sqrt D * a⁻¹ * b⁻¹) * q₁ - ((c ^ 2 - a * b) * a⁻¹ * b⁻¹) * q₂ := by
            field_simp [ha_ne, hb_ne]; ring
        _ = -(α₁ * α₂ * b⁻¹) * q₁ - (α₂ ^ 2 * b⁻¹) * q₂ := by rw [hα₁₂, hα₂_sq, hD_eq]
        _ = -(b⁻¹ * (α₁ * q₁ + α₂ * q₂) * α₂) := by ring
    rw [hc1, hc2]
    module
  · -- Case 2: Δ = 0 (degenerate 2-plane; Siegel transvection)
    have hc_sq : c ^ 2 = a * b := by dsimp [Δ] at hΔ_zero; linarith
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0] at hc_sq
      have hab : 0 < a * b := mul_pos hu hw
      linarith
    set n : V := c⁻¹ • (c • u - a • w)
    have hQn : Q n = 0 := by
      dsimp only [n]
      rw [QuadraticMap.map_smul, smul_eq_mul, quadraticForm_sub_polar, QuadraticMap.map_smul,
        QuadraticMap.map_smul, QuadraticMap.polar_smul_left, polar_smul_right_eq, hc_polar]
      change (c⁻¹ * c⁻¹) * (c * c * a + a * a * b - c * (a * (2 * c))) = 0
      have hc_num : c * c * a + a * a * b - c * (a * (2 * c)) = 0 := by
        linear_combination -a * hc_sq
      rw [hc_num, mul_zero]
    have hun : QuadraticMap.polar Q u n = 0 := by
      dsimp only [n]
      rw [polar_smul_right_eq, polar_sub_right_eq, polar_smul_right_eq, polar_smul_right_eq,
        QuadraticMap.polar_self, two_nsmul, hc_polar]
      change c⁻¹ * (c * (a + a) - a * (2 * c)) = 0
      ring
    have hw_eq : (a * c⁻¹) • w = u - n := by
      dsimp only [n]
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hc_ne, one_smul, smul_smul, mul_comm c⁻¹ a]
      module
    have hQun : Q (u - n) = a := by rw [quadraticForm_sub_polar, hQn, hun]; ring
    have hQun2 : Q (u - (2 : ℝ)⁻¹ • n) = a := by
      rw [quadraticForm_sub_polar, QuadraticMap.map_smul, hQn, polar_smul_right_eq, hun]
      ring
    have hQun_ne : Q (u - n) ≠ 0 := hQun ▸ ha_ne
    have hQun2_ne : Q (u - (2 : ℝ)⁻¹ • n) ≠ 0 := hQun2 ▸ ha_ne
    refine ⟨reflOf Q u ha_ne * reflOf Q (u - (2 : ℝ)⁻¹ • n) hQun2_ne, ?_,
      Or.inr ⟨u, u - (2 : ℝ)⁻¹ • n, ha_ne, hQun2_ne, rfl⟩⟩
    have hsq := sq_reflection_transvection_case Q u n ha_ne hQn hun
    have hrw : reflOf Q w (ne_of_gt hw) = reflOf Q (u - n) hQun_ne := by
      have hac_ne : a * c⁻¹ ≠ 0 := mul_ne_zero ha_ne (inv_ne_zero hc_ne)
      have hsmul := reflOf_smul_eq Q w (ne_of_gt hw) (a * c⁻¹) hac_ne (hw_eq ▸ hQun_ne)
      rw [← hsmul]
      congr 1
    rw [hrw]
    exact hsq
  · -- Case 3: Δ > 0 (definite 2-plane; Euclidean rotation)
    have haΔ : 0 < a * Δ := mul_pos hu hΔ_pos
    set s₁ : ℝ := Real.sqrt a
    set s₂ : ℝ := Real.sqrt (a * Δ)
    have hs₁_sq : s₁ ^ 2 = a := Real.sq_sqrt hu.le
    have hs₂_sq : s₂ ^ 2 = a * Δ := Real.sq_sqrt haΔ.le
    have hs₁_ne : s₁ ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    have hs₂_ne : s₂ ≠ 0 := (Real.sqrt_pos.mpr haΔ).ne'
    set e₁ : V := s₁⁻¹ • u
    set e₂ : V := s₂⁻¹ • (a • w - c • u)
    have he₁ : Q e₁ = 1 := by
      dsimp only [e₁]
      rw [QuadraticMap.map_smul, smul_eq_mul]
      have hsq : s₁⁻¹ * s₁⁻¹ = a⁻¹ := by rw [← _root_.sq, inv_pow, hs₁_sq]
      change (s₁⁻¹ * s₁⁻¹) * a = 1
      rw [hsq, inv_mul_cancel₀ ha_ne]
    have he₂ : Q e₂ = 1 := by
      dsimp only [e₂]
      rw [QuadraticMap.map_smul, smul_eq_mul, quadraticForm_sub_polar, QuadraticMap.map_smul,
        QuadraticMap.map_smul, QuadraticMap.polar_smul_left, polar_smul_right_eq, hwu_polar]
      have hsq : s₂⁻¹ * s₂⁻¹ = (a * Δ)⁻¹ := by rw [← _root_.sq, inv_pow, hs₂_sq]
      change (s₂⁻¹ * s₂⁻¹) * (a * a * b + c * c * a - a * (c * (2 * c))) = 1
      have hnum : a * a * b + c * c * a - a * (c * (2 * c)) = a * Δ := by dsimp [Δ]; ring
      rw [hsq, hnum, inv_mul_cancel₀ haΔ.ne']
    have he₁₂ : QuadraticMap.polar Q e₁ e₂ = 0 := by
      dsimp only [e₁, e₂]
      rw [QuadraticMap.polar_smul_left, polar_smul_right_eq, polar_sub_right_eq,
        polar_smul_right_eq, polar_smul_right_eq, hc_polar, QuadraticMap.polar_self, two_nsmul]
      change s₁⁻¹ * (s₂⁻¹ * (a * (2 * c) - c * (a + a))) = 0
      ring
    have hu_eq : u = s₁ • e₁ := by
      dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hs₁_ne, one_smul]
    set α₁ : ℝ := c * s₁⁻¹
    set α₂ : ℝ := s₂ * a⁻¹
    have hw_eq : w = α₁ • e₁ + α₂ • e₂ := by
      dsimp only [α₁, α₂, e₁, e₂]
      rw [smul_smul, smul_smul, smul_sub, smul_smul, smul_smul]
      have h1 : c * s₁⁻¹ * s₁⁻¹ = c * a⁻¹ := by
        rw [mul_assoc, ← _root_.sq, inv_pow, hs₁_sq]
      have h2 : s₂ * a⁻¹ * s₂⁻¹ * a = 1 := by
        calc
          s₂ * a⁻¹ * s₂⁻¹ * a = (s₂ * s₂⁻¹) * (a⁻¹ * a) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hs₂_ne, inv_mul_cancel₀ ha_ne, mul_one]
      have h3 : s₂ * a⁻¹ * s₂⁻¹ * c = c * a⁻¹ := by
        calc
          s₂ * a⁻¹ * s₂⁻¹ * c = (s₂ * s₂⁻¹) * (c * a⁻¹) := by ring
          _ = c * a⁻¹ := by rw [mul_inv_cancel₀ hs₂_ne, one_mul]
      rw [h1, h2, h3]
      module
    have hQw' : Q (α₁ • e₁ + α₂ • e₂) = b := by rw [← hw_eq]
    have hcs_sq : ((2 * c ^ 2) / (a * b) - 1) ^ 2 + (-(2 * c * Real.sqrt Δ) / (a * b)) ^ 2 = 1 := by
      have hab_ne : a * b ≠ 0 := mul_ne_zero ha_ne hb_ne
      have hsqΔ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
      field_simp [hab_ne]
      dsimp [Δ] at hsqΔ ⊢
      nlinarith [hsqΔ]
    obtain ⟨α, hcos, hsin⟩ := exists_cos_sin_of_sq_add_sq_eq_one hcs_sq
    refine ⟨planeRotOrthogonal Q e₁ e₂ he₁ he₂ he₁₂ ((2 : ℝ)⁻¹ * α), ?_,
      Or.inl ⟨planeRotOrthogonal Q e₁ e₂ he₁ he₂ he₁₂ ((4 : ℝ)⁻¹ * α), by
        rw [planeRotOrthogonal_sq]; congr 1; ring⟩⟩
    rw [planeRotOrthogonal_sq]
    have h2α : 2 * ((2 : ℝ)⁻¹ * α) = α := by ring
    rw [h2α]
    have hru : reflOf Q u (ne_of_gt hu) = reflOf Q e₁ (he₁ ▸ one_ne_zero) := by
      have hsmul := reflOf_smul_eq Q e₁ (he₁ ▸ one_ne_zero) s₁ hs₁_ne (hu_eq ▸ ne_of_gt hu)
      simpa only [← hu_eq] using hsmul
    have hrw : reflOf Q w (ne_of_gt hw) = reflOf Q (α₁ • e₁ + α₂ • e₂) (hQw' ▸ hb_ne) := by
      congr 1
    rw [hru, hrw]
    apply Subtype.ext
    apply LinearEquiv.ext
    intro y
    simp only [Subgroup.coe_mul, mul_apply_eq_comp]
    change planeRotLinear Q e₁ e₂ α y =
      ((reflOf Q e₁ (he₁ ▸ one_ne_zero) : orthogonalGroup Q) : V ≃ₗ[ℝ] V)
        (((reflOf Q (α₁ • e₁ + α₂ • e₂) (hQw' ▸ hb_ne) : orthogonalGroup Q) : V ≃ₗ[ℝ] V) y)
    rw [reflection_pair_ortho_basis Q e₁ e₂ α₁ α₂ he₁ he₁₂ (hQw' ▸ hb_ne) y, hQw']
    dsimp only [planeRotLinear, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hcos, hsin]
    have hα₁_sq : α₁ ^ 2 = c ^ 2 * a⁻¹ := by dsimp [α₁]; rw [mul_pow, inv_pow, hs₁_sq]
    have hα₂_sq : α₂ ^ 2 = Δ * a⁻¹ := by
      dsimp [α₂]; rw [mul_pow, inv_pow, hs₂_sq]; field_simp [ha_ne]
    have hα₁₂ : α₁ * α₂ = c * Real.sqrt Δ * a⁻¹ := by
      have hsq : (s₁⁻¹ * s₂) ^ 2 = Δ := by
        rw [mul_pow, inv_pow, hs₁_sq, hs₂_sq]; field_simp [ha_ne]
      have hpos : 0 ≤ s₁⁻¹ * s₂ :=
        mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      have heq : s₁⁻¹ * s₂ = Real.sqrt Δ := by rw [← Real.sqrt_sq hpos, hsq]
      dsimp [α₁, α₂]
      calc
        c * s₁⁻¹ * (s₂ * a⁻¹) = c * (s₁⁻¹ * s₂) * a⁻¹ := by ring
        _ = c * Real.sqrt Δ * a⁻¹ := by rw [heq]
    set q₁ := QuadraticMap.polar Q e₁ y
    set q₂ := QuadraticMap.polar Q e₂ y
    have hc1 : ((2 * c ^ 2) / (a * b) - 1 - 1) * ((2 : ℝ)⁻¹ * q₁) -
        (-(2 * c * Real.sqrt Δ) / (a * b)) * ((2 : ℝ)⁻¹ * q₂) =
        b⁻¹ * (α₁ * q₁ + α₂ * q₂) * α₁ - q₁ := by
      calc
        ((2 * c ^ 2) / (a * b) - 1 - 1) * ((2 : ℝ)⁻¹ * q₁) -
            (-(2 * c * Real.sqrt Δ) / (a * b)) * ((2 : ℝ)⁻¹ * q₂)
          = (c ^ 2 * a⁻¹ * b⁻¹ - 1) * q₁ + (c * Real.sqrt Δ * a⁻¹ * b⁻¹) * q₂ := by
            field_simp [ha_ne, hb_ne]; ring
        _ = (α₁ ^ 2 * b⁻¹ - 1) * q₁ + (α₁ * α₂ * b⁻¹) * q₂ := by rw [hα₁_sq, hα₁₂]
        _ = b⁻¹ * (α₁ * q₁ + α₂ * q₂) * α₁ - q₁ := by ring
    have hc2 : (-(2 * c * Real.sqrt Δ) / (a * b)) * ((2 : ℝ)⁻¹ * q₁) +
        ((2 * c ^ 2) / (a * b) - 1 - 1) * ((2 : ℝ)⁻¹ * q₂) =
        -(b⁻¹ * (α₁ * q₁ + α₂ * q₂) * α₂) := by
      calc
        (-(2 * c * Real.sqrt Δ) / (a * b)) * ((2 : ℝ)⁻¹ * q₁) +
            ((2 * c ^ 2) / (a * b) - 1 - 1) * ((2 : ℝ)⁻¹ * q₂)
          = -(c * Real.sqrt Δ * a⁻¹ * b⁻¹) * q₁ - ((a * b - c ^ 2) * a⁻¹ * b⁻¹) * q₂ := by
            field_simp [ha_ne, hb_ne]; ring
        _ = -(α₁ * α₂ * b⁻¹) * q₁ - (α₂ ^ 2 * b⁻¹) * q₂ := by rw [hα₁₂, hα₂_sq]
        _ = -(b⁻¹ * (α₁ * q₁ + α₂ * q₂) * α₂) := by ring
    rw [hc1, hc2]
    module

/-- The product of two reflections $\tau_u \tau_w$ whose supporting vectors have the same
non-zero quadratic-form sign ($Q(u), Q(w) > 0$ or $Q(u), Q(w) < 0$) is a square, hence direct,
in `O(Q)`. -/
theorem isDirect_reflectionOrthogonal_mul_of_same_sign (Q : QuadraticForm ℝ V) (u w : V)
    [Invertible (Q u)] [Invertible (Q w)]
    (hsign : (0 < Q u ∧ 0 < Q w) ∨ (Q u < 0 ∧ Q w < 0)) :
    IsDirect (orthogonalGroup Q) (reflectionOrthogonal Q u * reflectionOrthogonal Q w) := by
  rcases hsign with ⟨hu, hw⟩ | ⟨hu, hw⟩
  · obtain ⟨h, hh, _⟩ := exists_sq_eq_reflOf_mul_of_pos Q u w hu hw
    rw [← reflOf_eq_reflectionOrthogonal Q u (ne_of_gt hu),
      ← reflOf_eq_reflectionOrthogonal Q w (ne_of_gt hw), ← hh]
    exact isDirect_sq h
  · have hu' : 0 < (-Q) u := neg_pos.mpr hu
    have hw' : 0 < (-Q) w := neg_pos.mpr hw
    obtain ⟨h', hh', _⟩ := exists_sq_eq_reflOf_mul_of_pos (-Q) u w hu' hw'
    let h : orthogonalGroup Q := ⟨(h' : V ≃ₗ[ℝ] V), (neg_orthogonalGroup_mem_iff Q _).mp h'.2⟩
    have hprod : reflectionOrthogonal Q u * reflectionOrthogonal Q w = h ^ 2 := by
      rw [← reflOf_eq_reflectionOrthogonal Q u (ne_of_lt hu),
        ← reflOf_eq_reflectionOrthogonal Q w (ne_of_lt hw)]
      apply Subtype.ext
      apply LinearEquiv.ext
      intro y
      have hy := congrArg (fun g : orthogonalGroup (-Q) ↦ (g : V ≃ₗ[ℝ] V) y) hh'.symm
      simp only [_root_.pow_two, Subgroup.coe_mul, mul_apply_eq_comp] at hy ⊢
      rw [neg_reflOf_apply Q u (ne_of_lt hu) (ne_of_gt hu'),
        neg_reflOf_apply Q w (ne_of_lt hw) (ne_of_gt hw')] at hy
      exact hy
    rw [hprod]
    exact isDirect_sq h

/-- For a positive-definite quadratic form on a finite-dimensional real space, every element of
`specialOrthogonalWithin Q` is a direct isometry inside `specialOrthogonalWithin Q`. -/
theorem isDirect_specialOrthogonalWithin_of_posDef [FiniteDimensional ℝ V]
    {Q : QuadraticForm ℝ V} (hQ : Q.PosDef) (g : specialOrthogonalWithin Q) :
    IsDirect (specialOrthogonalWithin Q) g := by
  have hQ_nd : Q.Nondegenerate := hQ.anisotropic.nondegenerate
  let M : Submonoid (V ≃ₗ[ℝ] V) :=
    { carrier := {f | ∃ x : specialOrthogonalWithin Q,
        IsDirect (specialOrthogonalWithin Q) x ∧ ((x : orthogonalGroup Q) : V ≃ₗ[ℝ] V) = f}
      one_mem' := ⟨1, isDirect_one, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, rule_R1 hx hy, rfl⟩ }
  have hM : ∀ (u w : V) [Invertible (Q u)] [Invertible (Q w)],
      reflection Q u * reflection Q w ∈ M := by
    intro u w _ _
    have hu_pos : 0 < Q u := hQ _ (fun h0 ↦
      quadraticForm_ne_zero_of_invertible Q u (by rw [h0, map_zero]))
    have hw_pos : 0 < Q w := hQ _ (fun h0 ↦
      quadraticForm_ne_zero_of_invertible Q w (by rw [h0, map_zero]))
    obtain ⟨h, hh, hwit⟩ := exists_sq_eq_reflOf_mul_of_pos Q u w hu_pos hw_pos
    have hdet_h : LinearEquiv.det (h : V ≃ₗ[ℝ] V) = 1 := by
      rcases hwit with ⟨k, rfl⟩ | ⟨x, y, hx, hy, rfl⟩
      · exact det_eq_one_of_isDirect_orthogonalGroup hQ_nd (isDirect_sq k)
      · simp only [Subgroup.coe_mul, map_mul]
        let _ : Invertible (Q x) := (isUnit_iff_ne_zero.mpr hx).invertible
        let _ : Invertible (Q y) := (isUnit_iff_ne_zero.mpr hy).invertible
        rw [reflOf_eq_reflectionOrthogonal Q x hx, reflOf_eq_reflectionOrthogonal Q y hy,
          coe_reflectionOrthogonal, coe_reflectionOrthogonal, det_reflection, det_reflection]
        ext; norm_num
    let hso : specialOrthogonalWithin Q := ⟨h, (mem_specialOrthogonalWithin_iff).mpr hdet_h⟩
    have hdet_prod : LinearEquiv.det
        ((reflectionOrthogonal Q u * reflectionOrthogonal Q w : orthogonalGroup Q) :
          V ≃ₗ[ℝ] V) = 1 := by
      simp only [Subgroup.coe_mul, map_mul, coe_reflectionOrthogonal, det_reflection]
      ext; norm_num
    let prod_so : specialOrthogonalWithin Q :=
      ⟨reflectionOrthogonal Q u * reflectionOrthogonal Q w,
        (mem_specialOrthogonalWithin_iff).mpr hdet_prod⟩
    have hprod_eq : prod_so = hso ^ 2 := by
      apply Subtype.ext
      rw [Subgroup.coe_pow]
      change reflectionOrthogonal Q u * reflectionOrthogonal Q w = h ^ 2
      rw [hh, reflOf_eq_reflectionOrthogonal Q u hu_pos.ne',
        reflOf_eq_reflectionOrthogonal Q w hw_pos.ne']
    refine ⟨prod_so, hprod_eq ▸ isDirect_sq hso, ?_⟩
    simp [prod_so, coe_reflectionOrthogonal]
  have hle := specialOrthogonalGroup_le_of_reflection_mul_mem Q hQ_nd M hM
  have hg_so : ((g : orthogonalGroup Q) : V ≃ₗ[ℝ] V) ∈ specialOrthogonalGroup Q := by
    rw [mem_specialOrthogonalGroup_iff]
    exact ⟨(g : orthogonalGroup Q).2, (mem_specialOrthogonalWithin_iff).mp g.2⟩
  obtain ⟨x, hx, hxeq⟩ := hle hg_so
  have hgx : x = g := Subtype.ext (Subtype.ext hxeq)
  exact hgx ▸ hx

/-- For a positive-definite quadratic form on a finite-dimensional real space, every element of
`specialOrthogonalGroup Q` is a direct isometry inside `specialOrthogonalGroup Q`. -/
theorem isDirect_specialOrthogonalGroup_of_posDef [FiniteDimensional ℝ V]
    {Q : QuadraticForm ℝ V} (hQ : Q.PosDef) (g : specialOrthogonalGroup Q) :
    IsDirect (specialOrthogonalGroup Q) g := by
  have hdir := isDirect_specialOrthogonalWithin_of_posDef hQ
    ((specialOrthogonalWithinEquiv Q).symm g)
  rw [isDirect_iff_of_mulEquiv (specialOrthogonalWithinEquiv Q)] at hdir
  simpa using hdir

/-- For a negative-definite quadratic form on a finite-dimensional real space, every element of
`specialOrthogonalGroup Q` is a direct isometry inside `specialOrthogonalGroup Q`. -/
theorem isDirect_specialOrthogonalGroup_of_negDef [FiniteDimensional ℝ V]
    {Q : QuadraticForm ℝ V} (hQ : (-Q).PosDef) (g : specialOrthogonalGroup Q) :
    IsDirect (specialOrthogonalGroup Q) g := by
  let e : specialOrthogonalGroup (-Q) ≃* specialOrthogonalGroup Q :=
    { toFun := fun x ↦ ⟨(x : V ≃ₗ[ℝ] V), by
        have hx := (mem_specialOrthogonalGroup_iff).mp x.2
        exact (mem_specialOrthogonalGroup_iff).mpr
          ⟨(neg_orthogonalGroup_mem_iff Q _).mp hx.1, hx.2⟩⟩
      invFun := fun x ↦ ⟨(x : V ≃ₗ[ℝ] V), by
        have hx := (mem_specialOrthogonalGroup_iff).mp x.2
        exact (mem_specialOrthogonalGroup_iff).mpr
          ⟨(neg_orthogonalGroup_mem_iff Q _).mpr hx.1, hx.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  have hdir := isDirect_specialOrthogonalGroup_of_posDef hQ (e.symm g)
  rw [isDirect_iff_of_mulEquiv e] at hdir
  simpa using hdir

end SameSignReflectionPair

section ReflectionClassification

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Number of vectors `v` in a list `l` satisfying `Q v < 0`. -/
noncomputable def negReflectionCount (Q : QuadraticForm ℝ V) (l : List V) : ℕ :=
  by classical exact (l.filter (fun v ↦ decide (Q v < 0))).length

/-- `negReflectionCount` of the empty list is `0`. -/
@[simp]
theorem negReflectionCount_nil (Q : QuadraticForm ℝ V) :
    negReflectionCount Q [] = 0 := by
  unfold negReflectionCount; rfl

/-- Step formula for `negReflectionCount` on a cons list. -/
theorem negReflectionCount_cons (Q : QuadraticForm ℝ V) (v : V) (l : List V) :
    negReflectionCount Q (v :: l) =
      (if Q v < 0 then 1 else 0) + negReflectionCount Q l := by
  classical
  simp only [negReflectionCount, List.filter_cons, decide_eq_true_eq]
  split_ifs <;> simp [Nat.add_comm]

/-- Bundled product of reflections along a list of non-null vectors. -/
noncomputable def reflectionListProd (Q : QuadraticForm ℝ V) (l : List V)
    (hl : ∀ v ∈ l, Q v ≠ 0) : orthogonalGroup Q :=
  match l with
  | [] => 1
  | v :: vs =>
    let _ : Invertible (Q v) := (isUnit_iff_ne_zero.mpr (hl v List.mem_cons_self)).invertible
    reflectionOrthogonal Q v *
      reflectionListProd Q vs (fun w hw ↦ hl w (List.mem_cons_of_mem v hw))

/-- `reflectionListProd` on the empty list is `1`. -/
@[simp]
theorem reflectionListProd_nil (Q : QuadraticForm ℝ V) (hl : ∀ v ∈ ([] : List V), Q v ≠ 0) :
    reflectionListProd Q [] hl = 1 := by
  unfold reflectionListProd; rfl

/-- Step formula for `reflectionListProd` on a cons list. -/
theorem reflectionListProd_cons (Q : QuadraticForm ℝ V) (v : V) (vs : List V)
    (hl : ∀ w ∈ v :: vs, Q w ≠ 0) :
    let _ : Invertible (Q v) := (isUnit_iff_ne_zero.mpr (hl v List.mem_cons_self)).invertible
    reflectionListProd Q (v :: vs) hl =
      reflectionOrthogonal Q v *
        reflectionListProd Q vs (fun w hw ↦ hl w (List.mem_cons_of_mem v hw)) := by
  dsimp only
  conv_lhs => unfold reflectionListProd

/-- Determinant of a product of `l.length` reflections is `(-1) ^ l.length`. -/
theorem det_reflectionListProd [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V)
    (l : List V) (hl : ∀ v ∈ l, Q v ≠ 0) :
    LinearEquiv.det ((reflectionListProd Q l hl : orthogonalGroup Q) : V ≃ₗ[ℝ] V) =
      (-1 : ℝˣ) ^ l.length := by
  induction l with
  | nil => simp
  | cons v vs ih =>
    simp only [reflectionListProd_cons, Subgroup.coe_mul, map_mul, coe_reflectionOrthogonal,
      det_reflection, ih, List.length_cons, pow_succ']

/-- Spinor norm of a product of reflections is determined by the parity of `negReflectionCount`. -/
theorem orthogonalSpinorNorm_reflectionListProd [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (hQ : Q.Nondegenerate) (l : List V) (hl : ∀ v ∈ l, Q v ≠ 0) :
    orthogonalSpinorNorm Q hQ (reflectionListProd Q l hl) =
      (squareClassHom (-1 : ℝˣ)) ^ negReflectionCount Q l := by
  induction l with
  | nil => simp [negReflectionCount_nil]
  | cons v vs ih =>
    rw [reflectionListProd_cons, map_mul, ih, negReflectionCount_cons, pow_add]
    congr 1
    let _ : Invertible (Q v) := (isUnit_iff_ne_zero.mpr (hl v List.mem_cons_self)).invertible
    rw [orthogonalSpinorNorm_reflectionOrthogonal]
    rcases lt_or_gt_of_ne (hl v List.mem_cons_self) with hv | hv
    · simp only [hv, ↓reduceIte, pow_one, squareClassHom_eq_iff]
      exact (Units.squareClass_eq_squareClass_neg_one_iff_neg _).mpr (by simpa using hv)
    · have hnot : ¬ Q v < 0 := not_lt.mpr hv.le
      simp only [hnot, ↓reduceIte, pow_zero, squareClassHom_eq_one_iff, Units.isSquare_iff_pos]
      simpa using hv

private lemma reflectionOrthogonal_conj_eq (Q : QuadraticForm ℝ V) (u w : V)
    [Invertible (Q u)] [Invertible (Q w)] [Invertible (Q (reflection Q u w))] :
    reflectionOrthogonal Q u * reflectionOrthogonal Q w * reflectionOrthogonal Q u =
      reflectionOrthogonal Q (reflection Q u w) := by
  let _ : Invertible (Q ((reflectionOrthogonal Q u : V ≃ₗ[ℝ] V) w)) := by
    rw [coe_reflectionOrthogonal]; infer_instance
  have hconj := mul_reflectionOrthogonal_mul_inv Q (reflectionOrthogonal Q u) w
  rw [reflectionOrthogonal_inv] at hconj
  refine hconj.trans ?_
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  simp only [coe_reflectionOrthogonal, reflection_apply, invOf_eq_inv]

private def SameSign (Q : QuadraticForm ℝ V) (u w : V) : Prop :=
  (0 < Q u ∧ 0 < Q w) ∨ (Q u < 0 ∧ Q w < 0)

private lemma sameSign_of_eq {Q : QuadraticForm ℝ V} {u w w' : V} (hw : Q w' = Q w)
    (h : SameSign Q u w) : SameSign Q u w' := by
  unfold SameSign at h ⊢
  rwa [hw]

private lemma extract_same_sign_front (Q : QuadraticForm ℝ V) (l : List V)
    (hl : ∀ w ∈ l, Q w ≠ 0) {v₁ : V}
    (hex : ∃ u ∈ l, SameSign Q v₁ u) :
    ∃ (w' : V) (l' : List V) (hw' : Q w' ≠ 0) (hl' : ∀ z ∈ l', Q z ≠ 0),
      l'.length + 1 = l.length ∧
      SameSign Q v₁ w' ∧
      (let _ : Invertible (Q w') := (isUnit_iff_ne_zero.mpr hw').invertible
       reflectionListProd Q l hl = reflectionOrthogonal Q w' * reflectionListProd Q l' hl') ∧
      negReflectionCount Q l' + (if Q v₁ < 0 then 1 else 0) = negReflectionCount Q l := by
  induction l with
  | nil =>
    obtain ⟨u, hu, _⟩ := hex
    simp at hu
  | cons u us ih =>
    have hu_ne : Q u ≠ 0 := hl u List.mem_cons_self
    have hus : ∀ z ∈ us, Q z ≠ 0 := fun z hz ↦ hl z (List.mem_cons_of_mem u hz)
    by_cases hsame : SameSign Q v₁ u
    · refine ⟨u, us, hu_ne, hus, rfl, hsame, ?_, ?_⟩
      · dsimp only
        rw [reflectionListProd_cons]
      · rw [negReflectionCount_cons]
        have hiff : Q v₁ < 0 ↔ Q u < 0 := by
          rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨fun h ↦ absurd h1 (not_lt.mpr h.le), fun h ↦ absurd h2 (not_lt.mpr h.le)⟩
          · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
        by_cases hv1_neg : Q v₁ < 0
        · have hu_neg : Q u < 0 := hiff.mp hv1_neg
          simp only [hv1_neg, hu_neg, ↓reduceIte, Nat.add_comm]
        · have hu_not : ¬ Q u < 0 := mt hiff.mpr hv1_neg
          simp only [hv1_neg, hu_not, ↓reduceIte, Nat.add_comm]
    · have hex_us : ∃ z ∈ us, SameSign Q v₁ z := by
        obtain ⟨z, hz, hsz⟩ := hex
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact absurd hsz hsame
        · exact ⟨z, hz', hsz⟩
      obtain ⟨w', l', hw', hl', hlen', hsame', hprod', hneg'⟩ := ih hus hex_us
      let _ : Invertible (Q u) := (isUnit_iff_ne_zero.mpr hu_ne).invertible
      let _ : Invertible (Q w') := (isUnit_iff_ne_zero.mpr hw').invertible
      set w'' : V := reflection Q u w'
      have hw''_q : Q w'' = Q w' :=
        map_app_of_mem_orthogonalGroup (reflection_mem_orthogonalGroup Q u) w'
      have hw''_ne : Q w'' ≠ 0 := hw''_q ▸ hw'
      let _ : Invertible (Q w'') := (isUnit_iff_ne_zero.mpr hw''_ne).invertible
      have hswap : reflectionOrthogonal Q u * reflectionOrthogonal Q w' =
          reflectionOrthogonal Q w'' * reflectionOrthogonal Q u := by
        have hconj := reflectionOrthogonal_conj_eq Q u w'
        calc
          reflectionOrthogonal Q u * reflectionOrthogonal Q w'
            = (reflectionOrthogonal Q u * reflectionOrthogonal Q w' *
                reflectionOrthogonal Q u) * reflectionOrthogonal Q u := by
              rw [mul_assoc, mul_assoc, reflectionOrthogonal_mul_self, mul_one]
          _ = reflectionOrthogonal Q w'' * reflectionOrthogonal Q u := by rw [hconj]
      refine ⟨w'', u :: l', hw''_ne, ?_, ?_, sameSign_of_eq hw''_q hsame', ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hu_ne
        · exact hl' z hz'
      · simp only [List.length_cons] at hlen' ⊢
        omega
      · dsimp only at hprod' ⊢
        rw [reflectionListProd_cons, hprod', ← mul_assoc, hswap, mul_assoc, reflectionListProd_cons]
      · rw [negReflectionCount_cons, negReflectionCount_cons]
        omega

private lemma exists_sameSign_of_even_len_even_neg (Q : QuadraticForm ℝ V)
    (v₁ : V) (rest : List V) (hl : ∀ w ∈ v₁ :: rest, Q w ≠ 0)
    (heven_len : Even (v₁ :: rest).length) (heven_neg : Even (negReflectionCount Q (v₁ :: rest))) :
    ∃ u ∈ rest, SameSign Q v₁ u := by
  by_contra hnone
  push Not at hnone
  have hv₁_ne : Q v₁ ≠ 0 := hl v₁ List.mem_cons_self
  rcases lt_or_gt_of_ne hv₁_ne with hv₁ | hv₁
  · have hrest_pos : ∀ u ∈ rest, 0 < Q u := fun u hu ↦ by
      have hu_ne : Q u ≠ 0 := hl u (List.mem_cons_of_mem v₁ hu)
      rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
      · exact absurd (Or.inr ⟨hv₁, hu_neg⟩) (hnone u hu)
      · exact hu_pos
    have hrest_zero : ∀ (l : List V), (∀ u ∈ l, 0 < Q u) → negReflectionCount Q l = 0 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons u us ih =>
        intro hus
        have hu_not : ¬ Q u < 0 := not_lt.mpr (hus u List.mem_cons_self).le
        rw [negReflectionCount_cons]
        simp only [hu_not, ↓reduceIte, zero_add]
        exact ih (fun z hz ↦ hus z (List.mem_cons_of_mem u hz))
    rw [negReflectionCount_cons, hrest_zero rest hrest_pos] at heven_neg
    simp only [hv₁, ↓reduceIte] at heven_neg
    exact Nat.not_even_one heven_neg
  · have hrest_neg : ∀ u ∈ rest, Q u < 0 := fun u hu ↦ by
      have hu_ne : Q u ≠ 0 := hl u (List.mem_cons_of_mem v₁ hu)
      rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
      · exact hu_neg
      · exact absurd (Or.inl ⟨hv₁, hu_pos⟩) (hnone u hu)
    have hrest_eq : ∀ (l : List V), (∀ u ∈ l, Q u < 0) → negReflectionCount Q l = l.length := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons u us ih =>
        intro hus
        have hu_neg : Q u < 0 := hus u List.mem_cons_self
        rw [negReflectionCount_cons, List.length_cons,
          ih (fun z hz ↦ hus z (List.mem_cons_of_mem u hz))]
        simp only [hu_neg, ↓reduceIte, Nat.add_comm]
    have hv₁_not : ¬ Q v₁ < 0 := not_lt.mpr hv₁.le
    rw [negReflectionCount_cons, hrest_eq rest hrest_neg] at heven_neg
    simp only [hv₁_not, ↓reduceIte, zero_add] at heven_neg
    simp only [List.length_cons] at heven_len
    rw [Nat.even_add_one] at heven_len
    exact heven_len heven_neg

private lemma isDirect_reflectionListProd_aux (Q : QuadraticForm ℝ V) :
    ∀ n : ℕ, ∀ (l : List V) (hl : ∀ v ∈ l, Q v ≠ 0),
      l.length = n → Even l.length → Even (negReflectionCount Q l) →
        IsDirect (orthogonalGroup Q) (reflectionListProd Q l hl) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hl hlen heven_len heven_neg
    match l with
    | [] => simp
    | [v] => simp at heven_len
    | v₁ :: v₂ :: vs =>
      have hv₁_ne : Q v₁ ≠ 0 := hl v₁ List.mem_cons_self
      have hex := exists_sameSign_of_even_len_even_neg Q v₁ (v₂ :: vs) hl heven_len heven_neg
      obtain ⟨w', l', hw', hl', hlen', hsame', hprod', hneg'⟩ :=
        extract_same_sign_front Q (v₂ :: vs)
          (fun z hz ↦ hl z (List.mem_cons_of_mem v₁ hz)) hex
      let _ : Invertible (Q v₁) := (isUnit_iff_ne_zero.mpr hv₁_ne).invertible
      let _ : Invertible (Q w') := (isUnit_iff_ne_zero.mpr hw').invertible
      have hpair : IsDirect (orthogonalGroup Q)
          (reflectionOrthogonal Q v₁ * reflectionOrthogonal Q w') :=
        isDirect_reflectionOrthogonal_mul_of_same_sign Q v₁ w' hsame'
      have hl'_lt : l'.length < n := by
        simp only [List.length_cons] at hlen hlen'
        omega
      have hl'_even_len : Even l'.length := by
        obtain ⟨m, hm⟩ := heven_len
        refine ⟨m - 1, ?_⟩
        simp only [List.length_cons] at hm hlen'
        omega
      have hl'_even_neg : Even (negReflectionCount Q l') := by
        rw [negReflectionCount_cons] at heven_neg
        by_cases hv1_neg : Q v₁ < 0
        · simp only [hv1_neg, ↓reduceIte] at heven_neg hneg'
          obtain ⟨k, hk⟩ := heven_neg
          exact ⟨k - 1, by omega⟩
        · simp only [hv1_neg, ↓reduceIte] at heven_neg hneg'
          obtain ⟨k, hk⟩ := heven_neg
          exact ⟨k, by omega⟩
      rw [reflectionListProd_cons, hprod', ← mul_assoc]
      exact rule_R1 hpair (ih l'.length hl'_lt l' hl' rfl hl'_even_len hl'_even_neg)

/-- **Theorem ((a))**: A product of an odd number of reflections in `O(Q)` is
an indirect isometry. -/
theorem isIndirect_list_prod_reflectionOrthogonal_of_odd [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (hQ : Q.Nondegenerate) (l : List V) (hl : ∀ v ∈ l, Q v ≠ 0)
    (hodd : Odd l.length) :
    IsIndirect (orthogonalGroup Q) (reflectionListProd Q l hl) := by
  intro hdir
  have hdet := det_eq_one_of_isDirect_orthogonalGroup hQ hdir
  rw [det_reflectionListProd, hodd.neg_one_pow] at hdet
  have h1 : (-1 : ℝ) = (1 : ℝ) := congrArg Units.val hdet
  linarith

/-- **Theorem ((b))**: A product of an even number of reflections in `O(Q)`
whose supporting vectors contain an even number of negative-square vectors is a direct
isometry. -/
theorem isDirect_list_prod_reflectionOrthogonal_of_even_of_even_neg
    (Q : QuadraticForm ℝ V) (l : List V) (hl : ∀ v ∈ l, Q v ≠ 0)
    (heven_len : Even l.length) (heven_neg : Even (negReflectionCount Q l)) :
    IsDirect (orthogonalGroup Q) (reflectionListProd Q l hl) :=
  isDirect_reflectionListProd_aux Q l.length l hl rfl heven_len heven_neg

private lemma squareClassHom_neg_one_sq : (squareClassHom (-1 : ℝˣ)) ^ 2 = 1 := by
  rw [← map_pow]
  have hu : (-1 : ℝˣ) ^ 2 = 1 := by ext; norm_num
  rw [hu, map_one]

/-- **Theorem ((c))**: A product of reflections in `O(Q)` whose supporting
vectors contain an odd number of negative-square vectors is an indirect isometry (establishing
part (c) in particular when the product has even length). -/
theorem isIndirect_list_prod_reflectionOrthogonal_of_even_of_odd_neg [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (hQ : Q.Nondegenerate) (l : List V) (hl : ∀ v ∈ l, Q v ≠ 0)
    (hodd_neg : Odd (negReflectionCount Q l)) :
    IsIndirect (orthogonalGroup Q) (reflectionListProd Q l hl) := by
  intro hdir
  have hsp := orthogonalSpinorNorm_eq_one_of_isDirect hQ hdir
  rw [orthogonalSpinorNorm_reflectionListProd] at hsp
  obtain ⟨k, hk⟩ := hodd_neg
  rw [hk, pow_add, pow_mul, pow_one, squareClassHom_neg_one_sq, one_pow, one_mul,
    squareClassHom_eq_one_iff, Units.isSquare_iff_pos] at hsp
  norm_num at hsp

/-- Every element of `O(Q)` on a finite-dimensional nondegenerate real quadratic space is a finite
product of reflections along non-null vectors (Cartan–Dieudonné). -/
theorem exists_reflectionListProd_eq [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (hQ : Q.Nondegenerate) (g : orthogonalGroup Q) :
    ∃ (l : List V) (hl : ∀ v ∈ l, Q v ≠ 0), reflectionListProd Q l hl = g := by
  obtain ⟨rs, hrs, _, hprod⟩ := exists_reflectionOrthogonal_list_prod_eq Q hQ g
  suffices h : ∀ (rs : List (orthogonalGroup Q)),
      (∀ r ∈ rs, ∃ (v : V) (_ : Invertible (Q v)), reflectionOrthogonal Q v = r) →
      ∃ (l : List V) (hl : ∀ v ∈ l, Q v ≠ 0), reflectionListProd Q l hl = rs.prod by
    obtain ⟨l, hl, heq⟩ := h rs hrs
    exact ⟨l, hl, heq.trans hprod⟩
  intro rs
  induction rs with
  | nil =>
    intro _
    exact ⟨[], fun _ h ↦ by simp at h, rfl⟩
  | cons r rs ih =>
    intro hrs'
    obtain ⟨v, hv, rfl⟩ := hrs' r List.mem_cons_self
    obtain ⟨l, hl, heq⟩ := ih (fun r' hr' ↦ hrs' r' (List.mem_cons_of_mem _ hr'))
    have hv_ne : Q v ≠ 0 := quadraticForm_ne_zero_of_invertible Q v
    refine ⟨v :: l, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hv_ne
      · exact hl w hw'
    · rw [reflectionListProd_cons, List.prod_cons, ← heq]
      congr 1
      apply Subtype.ext
      apply LinearEquiv.ext
      intro y
      simp only [coe_reflectionOrthogonal, reflection_apply, invOf_eq_inv]

/-- Complete classification of elements of the orthogonal group `O(Q)` of a finite-dimensional
nondegenerate real quadratic space: `g ∈ O(Q)` is direct if and only if `det g = 1` and
`orthogonalSpinorNorm Q hQ g = 1` (equivalently, `g` is a product of an even number of
reflections with an even number of negative-norm supporting vectors). -/
theorem isDirect_orthogonalGroup_iff [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (hQ : Q.Nondegenerate) (g : orthogonalGroup Q) :
    IsDirect (orthogonalGroup Q) g ↔
      LinearEquiv.det (g : V ≃ₗ[ℝ] V) = 1 ∧ orthogonalSpinorNorm Q hQ g = 1 := by
  constructor
  · intro hdir
    exact ⟨det_eq_one_of_isDirect_orthogonalGroup hQ hdir,
      orthogonalSpinorNorm_eq_one_of_isDirect hQ hdir⟩
  · rintro ⟨hdet, hsp⟩
    obtain ⟨l, hl, rfl⟩ := exists_reflectionListProd_eq Q hQ g
    have heven_len : Even l.length := by
      rcases l.length.even_or_odd with hev | hodd
      · exact hev
      · exfalso
        rw [det_reflectionListProd, hodd.neg_one_pow] at hdet
        have h1 : (-1 : ℝ) = (1 : ℝ) := congrArg Units.val hdet
        linarith
    have heven_neg : Even (negReflectionCount Q l) := by
      rcases (negReflectionCount Q l).even_or_odd with hev | hodd
      · exact hev
      · exfalso
        rw [orthogonalSpinorNorm_reflectionListProd] at hsp
        obtain ⟨k, hk⟩ := hodd
        rw [hk, pow_add, pow_mul, pow_one, squareClassHom_neg_one_sq, one_pow, one_mul,
          squareClassHom_eq_one_iff, Units.isSquare_iff_pos] at hsp
        norm_num at hsp
    exact isDirect_list_prod_reflectionOrthogonal_of_even_of_even_neg Q l hl heven_len heven_neg

end ReflectionClassification

end Papers.arxiv_2203_04066
