module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ceballos, David A. Towers, "Abelian
   subalgebras and ideals of maximal dimension in Zinbiel algebras", arXiv:2202.03214,
   https://arxiv.org/abs/2202.03214, DOI: https://doi.org/10.1080/00927872.2022.2134409.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2202_03214.DimFiveCriteria

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Table 6: Complex 5-Dimensional Zinbiel Algebras with 1-Dimensional Annihilator (III)

Formalization of the 12 non-trivial, non-split complex 5-dimensional Zinbiel algebras
$Z_5^{48}$–$Z_5^{59}$ from Table 6 of Ceballos–Towers (`arXiv:2202.03214`, `main.tex`:461–501),
together with exact values of the invariants $\alpha(Z)$ and $\beta(Z)$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_03214.Z5_48`–`Z5_59`
- `Papers.arxiv_2202_03214.Z5_48_prec_apply`–`Z5_59_prec_apply`
- `Papers.arxiv_2202_03214.Z5_48_alpha_beta`–`Z5_59_alpha_beta`
- `Papers.arxiv_2202_03214.Z5_49_alpha_beta_ne_three`, `Z5_53_neg_one_alpha_beta`

## Source correspondence

- `main.tex` (`arXiv:2202.03214`):
  - Section 5, Table 6 (, L461–501).

## Formalization Notes

- For $Z_5^{49}$ (`main.tex`:471–472), Table 6 lists $\alpha(Z_5^{49}) = \beta(Z_5^{49}) = 3$.
  However, $e_1 + e_2$ annihilates every basis vector from the left and satisfies
  $[e_3, e_1 + e_2] = [e_4, e_1 + e_2] = [e_5, e_1 + e_2] = 0$, while
  $(Z_5^{49})^2 = \mathrm{span}\{e_3, e_4, e_5\}$. Hence
  $\mathrm{span}\{e_1 + e_2, e_3, e_4, e_5\}$ is a 4-dimensional abelian two-sided ideal, so the
  true invariants are $\alpha(Z_5^{49}) = \beta(Z_5^{49}) = 4$ (`Z5_49_alpha_beta` and
  `Z5_49_alpha_beta_ne_three`).
-/

public section

namespace Papers.arxiv_2202_03214

/-! ### Common helpers for Table 6 -/

section Helpers

private theorem isZinbielOp_structPrec_halfInt5
    (d : Fin 5 → Fin 5 → Fin 5 → ℤ)
    (h : ∀ i j k m : Fin 5,
      ∑ p : Fin 5, d i j p * d p k m = ∑ q : Fin 5, d i q m * (d j k q + d k j q)) :
    IsZinbielOp (structPrec (fun i j m ↦ (2⁻¹ : ℂ) * ((d i j m : ℚ) : ℂ))) := by
  rw [isZinbielOp_structPrec_iff]
  intro i j k m
  have hcast :
      (∑ p : Fin 5, ((d i j p : ℚ) : ℂ) * ((d p k m : ℚ) : ℂ)) =
        ∑ q : Fin 5, ((d i q m : ℚ) : ℂ) * (((d j k q : ℚ) : ℂ) + ((d k j q : ℚ) : ℂ)) := by
    have hq := congrArg (fun z : ℤ ↦ ((z : ℚ) : ℂ)) (h i j k m)
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_add]
      using hq
  calc (∑ p : Fin 5, (2⁻¹ : ℂ) * ((d i j p : ℚ) : ℂ) * ((2⁻¹ : ℂ) * ((d p k m : ℚ) : ℂ)))
      = (2⁻¹ * 2⁻¹ : ℂ) * ∑ p : Fin 5, ((d i j p : ℚ) : ℂ) * ((d p k m : ℚ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
    _ = (2⁻¹ * 2⁻¹ : ℂ) *
          ∑ q : Fin 5, ((d i q m : ℚ) : ℂ) * (((d j k q : ℚ) : ℂ) + ((d k j q : ℚ) : ℂ)) := by
        rw [hcast]
    _ = ∑ q : Fin 5, (2⁻¹ : ℂ) * ((d i q m : ℚ) : ℂ) *
          ((2⁻¹ : ℂ) * ((d j k q : ℚ) : ℂ) + (2⁻¹ : ℂ) * ((d k j q : ℚ) : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ by ring

private theorem finrank_le_three_of_sq1_pivot {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    (hsq1 : ∀ x : Fin 5 → ℂ, Z.prec x x 2 = x 1 * x 1)
    {p q : Fin 5} (hpq : (p = 3 ∧ q = 2) ∨ (p = 2 ∧ q = 3))
    (c : ℂ) (hc : c ≠ 0)
    (hpiv : ∀ v y : Fin 5 → ℂ, v 1 = 0 → y 0 = 0 → y 1 = 0 → y p = 0 →
      Z.prec v y 4 = c * (v 0 * y q))
    (S : Submodule ℂ (Fin 5 → ℂ)) (hab : ∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) :
    Module.finrank ℂ S ≤ 3 := by
  have hx1 : ∀ x ∈ S, x 1 = 0 := fun x hx ↦ by
    have h2 := congrFun (hab x hx x hx) 2
    rw [hsq1 x, Pi.zero_apply] at h2
    exact mul_self_eq_zero.mp h2
  by_cases h0 : ∀ x ∈ S, x 0 = 0
  · refine finrank_le_three_of_proj_inj S 2 3 4 fun x hx hx2 hx3 hx4 ↦ ?_
    ext i; fin_cases i <;> simp [h0 x hx, hx1 x hx, hx2, hx3, hx4]
  · push Not at h0
    obtain ⟨v, hv, hv0⟩ := h0
    refine finrank_le_three_of_proj_inj S 0 p 4 fun y hy hy0 hyp hy4 ↦ ?_
    have hv1 := hx1 v hv
    have hy1 := hx1 y hy
    have h4 := congrFun (hab v hv y hy) 4
    rw [hpiv v y hv1 hy0 hy1 hyp, Pi.zero_apply] at h4
    have hvy : v 0 * y q = 0 := (mul_eq_zero.mp h4).resolve_left hc
    have hyq : y q = 0 := (mul_eq_zero.mp hvy).resolve_left hv0
    ext i
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;>
      simp [hy0, hy1, hyp, hyq, hy4]

end Helpers

/-! ### Algebras `Z₅⁴⁸`–`Z₅⁵²` -/

private def c548 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 2 => 1
  | 0, 0, 4 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => -1
  | 0, 3, 4 => 1
  | 1, 0, 2 => -1
  | 1, 1, 3 => -1
  | 1, 2, 4 => 1
  | 1, 3, 4 => -1
  | 2, 0, 4 => -2
  | 2, 1, 4 => 2
  | 3, 0, 4 => 2
  | 3, 1, 4 => -2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁴⁸`. -/
noncomputable def Z5_48 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c548 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c548
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_48_prec_apply (x y : Fin 5 → ℂ) :
    Z5_48.prec x y =
      ![0, 0, x 0 * y 0 - x 1 * y 0, x 0 * y 1 - x 1 * y 1,
        x 0 * y 0 - x 0 * y 2 + x 0 * y 3 + x 1 * y 2 - x 1 * y 3 -
          2 * (x 2 * y 0) + 2 * (x 2 * y 1) + 2 * (x 3 * y 0) - 2 * (x 3 * y 1)] := by
  ext m; fin_cases m <;> simp [Z5_48, ofStruct_prec_apply, c548, Fin.sum_univ_five] <;> ring

/-- `α(Z₅⁴⁸) = 3` and `β(Z₅⁴⁸) = 3`. -/
theorem Z5_48_alpha_beta : alphaInv Z5_48 = 3 ∧ betaInv Z5_48 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_proj_inj S 2 3 4 fun x hx hx2 hx3 hx4 ↦ by
      have h4 := congrFun (hab x hx x hx) 4
      have h3 := congrFun (hab x hx x hx) 3
      rw [Z5_48_prec_apply] at h4 h3
      have hx0 : x 0 = 0 := by
        have h4' : x 0 * x 0 = 0 := by simpa [hx2, hx3] using h4
        exact mul_self_eq_zero.mp h4'
      have hx1 : x 1 = 0 := by
        have h3' : x 1 * x 1 = 0 := by simpa [hx0] using h3
        exact mul_self_eq_zero.mp h3'
      ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4])

private def c549 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 2 => 1
  | 0, 1, 3 => 1
  | 0, 2, 4 => -1
  | 0, 3, 4 => 1
  | 1, 0, 2 => -1
  | 1, 1, 3 => -1
  | 1, 2, 4 => 1
  | 1, 3, 4 => -1
  | 2, 0, 4 => -2
  | 2, 1, 4 => 2
  | 3, 0, 4 => 2
  | 3, 1, 4 => -2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁴⁹`. -/
noncomputable def Z5_49 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c549 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c549
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_49_prec_apply (x y : Fin 5 → ℂ) :
    Z5_49.prec x y =
      ![0, 0, x 0 * y 0 - x 1 * y 0, x 0 * y 1 - x 1 * y 1,
        -(x 0 * y 2) + x 0 * y 3 + x 1 * y 2 - x 1 * y 3 -
          2 * (x 2 * y 0) + 2 * (x 2 * y 1) + 2 * (x 3 * y 0) - 2 * (x 3 * y 1)] := by
  ext m; fin_cases m <;> simp [Z5_49, ofStruct_prec_apply, c549, Fin.sum_univ_five] <;> ring

/-- `α(Z₅⁴⁹) = 4` and `β(Z₅⁴⁹) = 4`, witnessed by the 4-dimensional abelian ideal
`span{e₁ + e₂, e₃, e₄, e₅}`. -/
theorem Z5_49_alpha_beta : alphaInv Z5_49 = 4 ∧ betaInv Z5_49 = 4 := by
  let v : Fin 4 → (Fin 5 → ℂ) :=
    ![Pi.single 0 1 + Pi.single 1 1, Pi.single 2 1, Pi.single 3 1, Pi.single 4 1]
  have hv1 : Pi.single (2 : Fin 5) (1 : ℂ) ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.subset_span ⟨1, rfl⟩
  have hv2 : Pi.single (3 : Fin 5) (1 : ℂ) ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.subset_span ⟨2, rfl⟩
  have hv3 : Pi.single (4 : Fin 5) (1 : ℂ) ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.subset_span ⟨3, rfl⟩
  exact alpha_beta_eq_four_of_span Z5_49 (i := 0) (j := 0) (m := 2) (by simp)
    (isIdeal_of_prec_mem5 fun x y ↦ by
      rw [Z5_49_prec_apply]; exact vec5_two_three_four_mem_span hv1 hv2 hv3 _ _ _)
    ((isAbelian_span_range_iff v).mpr fun a b ↦ by
      fin_cases a <;> fin_cases b <;> ext m <;> fin_cases m <;> simp [v])
    (finrank_span_range_eq_of_tri v ![0, 2, 3, 4]
      (fun a ↦ by fin_cases a <;> simp [v])
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [v]))

/-- The invariants of `Z₅⁴⁹` satisfy `α(Z₅⁴⁹) ≠ 3` and `β(Z₅⁴⁹) ≠ 3`. -/
theorem Z5_49_alpha_beta_ne_three : alphaInv Z5_49 ≠ 3 ∧ betaInv Z5_49 ≠ 3 := by
  obtain ⟨hα, hβ⟩ := Z5_49_alpha_beta
  omega

private def c550 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 2, 4 => -1
  | 0, 3, 4 => 1
  | 1, 0, 3 => 1
  | 1, 2, 4 => -1
  | 1, 3, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁵⁰`. -/
noncomputable def Z5_50 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c550 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c550
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_50_prec_apply (x y : Fin 5 → ℂ) :
    Z5_50.prec x y =
      ![0, 0, x 0 * y 1, x 1 * y 0,
        -(x 0 * y 2) + x 0 * y 3 - x 1 * y 2 + x 1 * y 3] := by
  ext m; fin_cases m <;> simp [Z5_50, ofStruct_prec_apply, c550, Fin.sum_univ_five]; ring

/-- `α(Z₅⁵⁰) = 3` and `β(Z₅⁵⁰) = 3`. -/
theorem Z5_50_alpha_beta : alphaInv Z5_50 = 3 ∧ betaInv Z5_50 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ by
      by_cases h0 : ∀ x ∈ S, x 0 = 0
      · by_cases h1 : ∀ x ∈ S, x 1 = 0
        · refine finrank_le_three_of_proj_inj S 2 3 4 fun x hx hx2 hx3 hx4 ↦ ?_
          ext i; fin_cases i <;> simp [h0 x hx, h1 x hx, hx2, hx3, hx4]
        · push Not at h1
          obtain ⟨w, hw, hw1⟩ := h1
          refine finrank_le_three_of_proj_inj S 1 2 4 fun y hy hy1 hy2 hy4 ↦ ?_
          have hw0 := h0 w hw
          have hy0 := h0 y hy
          have h4 := congrFun (hab w hw y hy) 4
          have hy3 : y 3 = 0 :=
            (mul_eq_zero.mp (by simpa [hw0, hy2] using h4)).resolve_left hw1
          ext i; fin_cases i <;> simp [hy0, hy1, hy2, hy3, hy4]
      · push Not at h0
        obtain ⟨v, hv, hv0⟩ := h0
        have hy1 : ∀ y ∈ S, y 1 = 0 := fun y hy ↦ by
          have h2 := congrFun (hab v hv y hy) 2
          rw [Z5_50_prec_apply] at h2
          exact (mul_eq_zero.mp h2).resolve_left hv0
        refine finrank_le_three_of_proj_inj S 0 2 4 fun y hy hy0 hy2 hy4 ↦ ?_
        have hv1 := hy1 v hv
        have hy1' := hy1 y hy
        have h4 := congrFun (hab v hv y hy) 4
        have hy3 : y 3 = 0 :=
          (mul_eq_zero.mp (by simpa [hv1, hy2] using h4)).resolve_left hv0
        ext i; fin_cases i <;> simp [hy0, hy1', hy2, hy3, hy4])

private def c551 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 2, 4 => -1
  | 0, 3, 4 => 1
  | 1, 0, 3 => 1
  | 1, 1, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁵¹`. -/
noncomputable def Z5_51 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c551 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c551
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_51_prec_apply (x y : Fin 5 → ℂ) :
    Z5_51.prec x y =
      ![0, 0, x 0 * y 1, x 1 * y 0, -(x 0 * y 2) + x 0 * y 3 + x 1 * y 1] := by
  ext m; fin_cases m <;> simp [Z5_51, ofStruct_prec_apply, c551, Fin.sum_univ_five]

/-- `α(Z₅⁵¹) = 3` and `β(Z₅⁵¹) = 3`. -/
theorem Z5_51_alpha_beta : alphaInv Z5_51 = 3 ∧ betaInv Z5_51 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ by
      by_cases h0 : ∀ x ∈ S, x 0 = 0
      · refine finrank_le_three_of_proj_inj S 2 3 4 fun x hx hx2 hx3 hx4 ↦ ?_
        have hx0 := h0 x hx
        have h4 := congrFun (hab x hx x hx) 4
        have hx1 : x 1 = 0 := mul_self_eq_zero.mp (by simpa [hx0] using h4)
        ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4]
      · push Not at h0
        obtain ⟨v, hv, hv0⟩ := h0
        refine finrank_le_three_of_proj_inj S 0 2 4 fun y hy hy0 hy2 hy4 ↦ ?_
        have h2 := congrFun (hab v hv y hy) 2
        rw [Z5_51_prec_apply] at h2
        have hy1 : y 1 = 0 := (mul_eq_zero.mp h2).resolve_left hv0
        have h4 := congrFun (hab v hv y hy) 4
        have hy3 : y 3 = 0 :=
          (mul_eq_zero.mp (by simpa [hy1, hy2] using h4)).resolve_left hv0
        ext i; fin_cases i <;> simp [hy0, hy1, hy2, hy3, hy4])

private def c552 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 2, 4 => -1
  | 0, 3, 4 => 1
  | 1, 0, 3 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁵²`. -/
noncomputable def Z5_52 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c552 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c552
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_52_prec_apply (x y : Fin 5 → ℂ) :
    Z5_52.prec x y = ![0, 0, x 0 * y 1, x 1 * y 0, -(x 0 * y 2) + x 0 * y 3] := by
  ext m; fin_cases m <;> simp [Z5_52, ofStruct_prec_apply, c552, Fin.sum_univ_five]

/-- `α(Z₅⁵²) = 4` and `β(Z₅⁵²) = 4`. -/
theorem Z5_52_alpha_beta : alphaInv Z5_52 = 4 ∧ betaInv Z5_52 = 4 :=
  dim5_alpha_beta_four_1234 Z5_52 (i := 0) (j := 1) (m := 2) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

/-! ### Algebras `Z₅⁵³(α)`–`Z₅⁵⁹` -/

private def c553 (α : ℂ) : Fin 5 → Fin 5 → Fin 5 → ℂ
  | 0, 1, 3 => 1
  | 0, 2, 4 => α + 1
  | 1, 0, 3 => α
  | 1, 1, 2 => 1
  | 1, 3, 4 => 2 * α
  | 2, 0, 4 => 2 * α * (α + 1)
  | 3, 1, 4 => 2 * (α + 1)
  | _, _, _ => 0

private theorem c553_out01 (α : ℂ) (a b : Fin 5) :
    c553 α a b 0 = 0 ∧ c553 α a b 1 = 0 := by
  fin_cases a <;> fin_cases b <;> simp [c553]

private theorem c553_four_left (α : ℂ) (b m : Fin 5) : c553 α 4 b m = 0 := by
  fin_cases b <;> fin_cases m <;> simp [c553]

private theorem c553_four_right (α : ℂ) (a m : Fin 5) : c553 α a 4 m = 0 := by
  fin_cases a <;> fin_cases m <;> simp [c553]

private theorem c553_two_three_ne_four (α : ℂ) (a m : Fin 5) (hm : m ≠ 4) :
    c553 α 2 a m = 0 ∧ c553 α 3 a m = 0 ∧ c553 α a 2 m = 0 ∧ c553 α a 3 m = 0 := by
  fin_cases a <;> fin_cases m <;> simp_all [c553]

private theorem c553_ge_two_two_three (α : ℂ) (a b : Fin 5) (h : 2 ≤ a.1 ∨ 2 ≤ b.1) :
    c553 α a b 2 = 0 ∧ c553 α a b 3 = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all [c553]

private theorem isZinbielOp_c553 (α : ℂ) : IsZinbielOp (structPrec (c553 α)) := by
  rw [isZinbielOp_structPrec_iff]
  intro i j k m
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [(c553_out01 α _ _).1, (c553_out01 α _ _).2,
    c553_four_left, c553_four_right, zero_mul, mul_zero, add_zero, zero_add]
  rcases eq_or_ne m 4 with rfl | hm4
  · rcases lt_or_ge i.1 2 with hi | hi
    · rcases lt_or_ge j.1 2 with hj | hj
      · rcases lt_or_ge k.1 2 with hk | hk
        · have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
          have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
          have hk01 : k = 0 ∨ k = 1 := by fin_cases k <;> simp_all
          rcases hi01 with rfl | rfl <;> rcases hj01 with rfl | rfl <;>
            rcases hk01 with rfl | rfl <;> simp [c553] <;> ring
        · have hjk := c553_ge_two_two_three α j k (Or.inr hk)
          have hkj := c553_ge_two_two_three α k j (Or.inl hk)
          have hk23 : c553 α 2 k 4 = 0 ∧ c553 α 3 k 4 = 0 := by fin_cases k <;> simp_all [c553]
          simp [hjk.1, hjk.2, hkj.1, hkj.2, hk23.1, hk23.2]
      · have hij := c553_ge_two_two_three α i j (Or.inr hj)
        have hjk := c553_ge_two_two_three α j k (Or.inl hj)
        have hkj := c553_ge_two_two_three α k j (Or.inr hj)
        simp [hij.1, hij.2, hjk.1, hjk.2, hkj.1, hkj.2]
    · have hij := c553_ge_two_two_three α i j (Or.inl hi)
      have hi23 : c553 α i 2 4 = 0 ∧ c553 α i 3 4 = 0 := by fin_cases i <;> simp_all [c553]
      simp [hij.1, hij.2, hi23.1, hi23.2]
  · simp [(c553_two_three_ne_four α k m hm4).1, (c553_two_three_ne_four α k m hm4).2.1,
      (c553_two_three_ne_four α i m hm4).2.2.1, (c553_two_three_ne_four α i m hm4).2.2.2]

/-- The parametric 5-dimensional complex Zinbiel algebra `Z₅⁵³(α)`. -/
def Z5_53 (α : ℂ) : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (c553 α) (isZinbielOp_c553 α)

@[simp] theorem Z5_53_prec_apply (α : ℂ) (x y : Fin 5 → ℂ) :
    (Z5_53 α).prec x y =
      ![0, 0, x 1 * y 1, x 0 * y 1 + α * (x 1 * y 0),
        (α + 1) * (x 0 * y 2) + 2 * α * (x 1 * y 3) +
          2 * α * (α + 1) * (x 2 * y 0) + 2 * (α + 1) * (x 3 * y 1)] := by
  ext m; fin_cases m <;> simp [Z5_53, ofStruct_prec_apply, c553, Fin.sum_univ_five] <;> ring

/-- For `α ≠ -1`, `α(Z₅⁵³(α)) = 3` and `β(Z₅⁵³(α)) = 3`. -/
theorem Z5_53_alpha_beta (α : ℂ) (hα : α ≠ -1) :
    alphaInv (Z5_53 α) = 3 ∧ betaInv (Z5_53 α) = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq1_pivot (by simp) (Or.inl ⟨rfl, rfl⟩) (α + 1)
      (add_eq_zero_iff_eq_neg.not.mpr hα)
      (fun v y hv1 hy0 hy1 _ ↦ by simp [hv1, hy0, hy1]))

/-- At the excluded parameter `α = -1`, `α(Z₅⁵³(-1)) = 4` and `β(Z₅⁵³(-1)) = 4`. -/
theorem Z5_53_neg_one_alpha_beta :
    alphaInv (Z5_53 (-1)) = 4 ∧ betaInv (Z5_53 (-1)) = 4 :=
  dim5_alpha_beta_four_0234 (Z5_53 (-1)) (i := 1) (j := 1) (m := 2) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c554 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 3 => 1
  | 0, 2, 4 => 1
  | 1, 0, 4 => 1
  | 1, 1, 2 => 1
  | 3, 1, 4 => 2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁵⁴`. -/
noncomputable def Z5_54 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c554 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c554
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_54_prec_apply (x y : Fin 5 → ℂ) :
    Z5_54.prec x y =
      ![0, 0, x 1 * y 1, x 0 * y 1, x 0 * y 2 + x 1 * y 0 + 2 * (x 3 * y 1)] := by
  ext m; fin_cases m <;> simp [Z5_54, ofStruct_prec_apply, c554, Fin.sum_univ_five]; ring

/-- `α(Z₅⁵⁴) = 3` and `β(Z₅⁵⁴) = 3`. -/
theorem Z5_54_alpha_beta : alphaInv Z5_54 = 3 ∧ betaInv Z5_54 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq1_pivot (by simp) (Or.inl ⟨rfl, rfl⟩) 1 one_ne_zero
      (fun v y hv1 _ hy1 _ ↦ by simp [hv1, hy1]))

private def d555 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 4 => 2
  | 0, 1, 3 => 2
  | 0, 2, 4 => 1
  | 1, 0, 3 => -1
  | 1, 1, 2 => 2
  | 1, 3, 4 => -2
  | 2, 0, 4 => -1
  | 3, 1, 4 => 2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁵⁵`. -/
noncomputable def Z5_55 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ (2⁻¹ : ℂ) * ((d555 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_halfInt5 d555
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_55_prec_apply (x y : Fin 5 → ℂ) :
    Z5_55.prec x y =
      ![0, 0, x 1 * y 1, x 0 * y 1 - (1 / 2 : ℂ) * (x 1 * y 0),
        x 0 * y 0 + (1 / 2 : ℂ) * (x 0 * y 2) - x 1 * y 3 -
          (1 / 2 : ℂ) * (x 2 * y 0) + x 3 * y 1] := by
  ext m; fin_cases m <;> simp [Z5_55, ofStruct_prec_apply, d555, Fin.sum_univ_five] <;> ring

/-- `α(Z₅⁵⁵) = 3` and `β(Z₅⁵⁵) = 3`. -/
theorem Z5_55_alpha_beta : alphaInv Z5_55 = 3 ∧ betaInv Z5_55 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq1_pivot (by simp) (Or.inl ⟨rfl, rfl⟩) (2⁻¹ : ℂ) (by norm_num)
      (fun v y hv1 hy0 hy1 _ ↦ by simp [hv1, hy0, hy1]))

private def d556 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 3 => 2
  | 0, 2, 4 => 1
  | 1, 0, 3 => -1
  | 1, 1, 2 => 2
  | 1, 2, 4 => 2
  | 1, 3, 4 => -2
  | 2, 0, 4 => -1
  | 2, 1, 4 => 4
  | 3, 1, 4 => 2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁵⁶`. -/
noncomputable def Z5_56 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ (2⁻¹ : ℂ) * ((d556 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_halfInt5 d556
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_56_prec_apply (x y : Fin 5 → ℂ) :
    Z5_56.prec x y =
      ![0, 0, x 1 * y 1, x 0 * y 1 - (1 / 2 : ℂ) * (x 1 * y 0),
        (1 / 2 : ℂ) * (x 0 * y 2) + x 1 * y 2 - x 1 * y 3 -
          (1 / 2 : ℂ) * (x 2 * y 0) + 2 * (x 2 * y 1) + x 3 * y 1] := by
  ext m; fin_cases m <;> simp [Z5_56, ofStruct_prec_apply, d556, Fin.sum_univ_five] <;> ring

/-- `α(Z₅⁵⁶) = 3` and `β(Z₅⁵⁶) = 3`. -/
theorem Z5_56_alpha_beta : alphaInv Z5_56 = 3 ∧ betaInv Z5_56 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq1_pivot (by simp) (Or.inl ⟨rfl, rfl⟩) (2⁻¹ : ℂ) (by norm_num)
      (fun v y hv1 hy0 hy1 _ ↦ by simp [hv1, hy0, hy1]))

private def d557 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 4 => 2
  | 0, 1, 3 => 2
  | 0, 2, 4 => 1
  | 1, 0, 3 => -1
  | 1, 1, 2 => 2
  | 1, 2, 4 => 2
  | 1, 3, 4 => -2
  | 2, 0, 4 => -1
  | 2, 1, 4 => 4
  | 3, 1, 4 => 2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁵⁷`. -/
noncomputable def Z5_57 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ (2⁻¹ : ℂ) * ((d557 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_halfInt5 d557
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_57_prec_apply (x y : Fin 5 → ℂ) :
    Z5_57.prec x y =
      ![0, 0, x 1 * y 1, x 0 * y 1 - (1 / 2 : ℂ) * (x 1 * y 0),
        x 0 * y 0 + (1 / 2 : ℂ) * (x 0 * y 2) + x 1 * y 2 - x 1 * y 3 -
          (1 / 2 : ℂ) * (x 2 * y 0) + 2 * (x 2 * y 1) + x 3 * y 1] := by
  ext m; fin_cases m <;> simp [Z5_57, ofStruct_prec_apply, d557, Fin.sum_univ_five] <;> ring

/-- `α(Z₅⁵⁷) = 3` and `β(Z₅⁵⁷) = 3`. -/
theorem Z5_57_alpha_beta : alphaInv Z5_57 = 3 ∧ betaInv Z5_57 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq1_pivot (by simp) (Or.inl ⟨rfl, rfl⟩) (2⁻¹ : ℂ) (by norm_num)
      (fun v y hv1 hy0 hy1 _ ↦ by simp [hv1, hy0, hy1]))

private def c558 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 3 => 1
  | 0, 3, 4 => 1
  | 1, 0, 3 => -1
  | 1, 1, 2 => 1
  | 1, 2, 4 => 1
  | 2, 1, 4 => 2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁵⁸`. -/
noncomputable def Z5_58 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c558 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c558
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_58_prec_apply (x y : Fin 5 → ℂ) :
    Z5_58.prec x y =
      ![0, 0, x 1 * y 1, x 0 * y 1 - x 1 * y 0,
        x 0 * y 3 + x 1 * y 2 + 2 * (x 2 * y 1)] := by
  ext m; fin_cases m <;> simp [Z5_58, ofStruct_prec_apply, c558, Fin.sum_univ_five] <;> ring

/-- `α(Z₅⁵⁸) = 3` and `β(Z₅⁵⁸) = 3`. -/
theorem Z5_58_alpha_beta : alphaInv Z5_58 = 3 ∧ betaInv Z5_58 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_sq1_pivot (by simp) (Or.inr ⟨rfl, rfl⟩) 1 one_ne_zero
      (fun v y hv1 _ hy1 _ ↦ by simp [hv1, hy1]))

private def c559 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 4 => 1
  | 0, 1, 3 => 1
  | 1, 0, 3 => -1
  | 1, 1, 2 => 1
  | 1, 2, 4 => 1
  | 1, 3, 4 => 1
  | 2, 1, 4 => 2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁵⁹`. -/
noncomputable def Z5_59 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c559 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c559
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_59_prec_apply (x y : Fin 5 → ℂ) :
    Z5_59.prec x y =
      ![0, 0, x 1 * y 1, x 0 * y 1 - x 1 * y 0,
        x 0 * y 0 + x 1 * y 2 + x 1 * y 3 + 2 * (x 2 * y 1)] := by
  ext m; fin_cases m <;> simp [Z5_59, ofStruct_prec_apply, c559, Fin.sum_univ_five] <;> ring

/-- `α(Z₅⁵⁹) = 3` and `β(Z₅⁵⁹) = 3`. -/
theorem Z5_59_alpha_beta : alphaInv Z5_59 = 3 ∧ betaInv Z5_59 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ finrank_le_three_of_proj_inj S 2 3 4 fun x hx hx2 hx3 hx4 ↦ by
      have h2 := congrFun (hab x hx x hx) 2
      have h4 := congrFun (hab x hx x hx) 4
      rw [Z5_59_prec_apply] at h2 h4
      have hx1 : x 1 = 0 := mul_self_eq_zero.mp h2
      have hx0 : x 0 = 0 := by
        have h4' : x 0 * x 0 = 0 := by simpa [hx1] using h4
        exact mul_self_eq_zero.mp h4'
      ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4])

end Papers.arxiv_2202_03214
