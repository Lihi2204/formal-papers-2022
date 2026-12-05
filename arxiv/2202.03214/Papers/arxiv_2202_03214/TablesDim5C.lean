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
# Table 5: Complex 5-Dimensional Zinbiel Algebras with 1-Dimensional Annihilator (II)

Formalization of the 16 non-trivial, non-split complex 5-dimensional Zinbiel algebras
$Z_5^{32}$–$Z_5^{47}$ from Table 5 of Ceballos–Towers (`arXiv:2202.03214`, `main.tex`:413–456),
together with exact values of the invariants $\alpha(Z)$ and $\beta(Z)$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_03214.Z5_32`–`Z5_47`
- `Papers.arxiv_2202_03214.Z5_32_prec_apply`–`Z5_47_prec_apply`
- `Papers.arxiv_2202_03214.Z5_32_alpha_beta`–`Z5_47_alpha_beta`

## Source correspondence

- `main.tex` (`arXiv:2202.03214`):
  - Section 5, Table 5 (, L413–456).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_03214

/-! ### Common helpers for Table 5 -/

section Helpers

private theorem isZinbielOp_of_two_four_ann5 (c : Fin 5 → Fin 5 → Fin 5 → ℂ)
    (hout : ∀ i j p : Fin 5, p ≠ 2 → p ≠ 4 → c i j p = 0)
    (hl : ∀ k m : Fin 5, c 2 k m = 0 ∧ c 4 k m = 0)
    (hsym2 : ∀ j k : Fin 5, c j k 2 + c k j 2 = 0)
    (hr4 : ∀ i m : Fin 5, c i 4 m = 0) :
    IsZinbielOp (structPrec c) := by
  rw [isZinbielOp_structPrec_iff]
  intro i j k m
  have hL : ∀ p : Fin 5, c i j p * c p k m = 0 := fun p ↦ by
    by_cases hp2 : p = 2
    · subst hp2; rw [(hl k m).1, mul_zero]
    · by_cases hp4 : p = 4
      · subst hp4; rw [(hl k m).2, mul_zero]
      · rw [hout i j p hp2 hp4, zero_mul]
  have hR : ∀ q : Fin 5, c i q m * (c j k q + c k j q) = 0 := fun q ↦ by
    by_cases hq2 : q = 2
    · subst hq2; rw [hsym2 j k, mul_zero]
    · by_cases hq4 : q = 4
      · subst hq4; rw [hr4 i m, zero_mul]
      · rw [hout j k q hq2 hq4, hout k j q hq2 hq4, add_zero, mul_zero]
  simp [Finset.sum_eq_zero (fun p _ ↦ hL p), Finset.sum_eq_zero (fun q _ ↦ hR q)]

private theorem dim5_alpha_beta_three_024 {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    (h013 : ∀ x y : Fin 5 → ℂ, Z.prec x y 0 = 0 ∧ Z.prec x y 1 = 0 ∧ Z.prec x y 3 = 0)
    (hab : ∀ a b : Fin 3,
      Z.prec (Pi.single (![0, 2, 4] a) 1) (Pi.single (![0, 2, 4] b) 1) = 0)
    (hup : ∀ S : Submodule ℂ (Fin 5 → ℂ),
      (∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) → Module.finrank ℂ S ≤ 3) :
    alphaInv Z = 3 ∧ betaInv Z = 3 :=
  alpha_beta_eq_three
    (isIdeal_of_prec_mem5 fun x y ↦
      mem_coord_span5 ![0, 2, 4] _ fun p hp ↦ by
        fin_cases p
        · exact ⟨0, rfl⟩
        · exact (hp (h013 x y).2.1).elim
        · exact ⟨1, rfl⟩
        · exact (hp (h013 x y).2.2).elim
        · exact ⟨2, rfl⟩)
    ((isAbelian_span_range_iff _).mpr hab)
    (finrank_coord_span5 ![0, 2, 4] (by decide))
    hup

private theorem dim5_alpha_beta_three_124 {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    (h013 : ∀ x y : Fin 5 → ℂ, Z.prec x y 0 = 0 ∧ Z.prec x y 1 = 0 ∧ Z.prec x y 3 = 0)
    (hab : ∀ a b : Fin 3,
      Z.prec (Pi.single (![1, 2, 4] a) 1) (Pi.single (![1, 2, 4] b) 1) = 0)
    (hup : ∀ S : Submodule ℂ (Fin 5 → ℂ),
      (∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) → Module.finrank ℂ S ≤ 3) :
    alphaInv Z = 3 ∧ betaInv Z = 3 :=
  alpha_beta_eq_three
    (isIdeal_of_prec_mem5 fun x y ↦
      mem_coord_span5 ![1, 2, 4] _ fun p hp ↦ by
        fin_cases p
        · exact (hp (h013 x y).1).elim
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact (hp (h013 x y).2.2).elim
        · exact ⟨2, rfl⟩)
    ((isAbelian_span_range_iff _).mpr hab)
    (finrank_coord_span5 ![1, 2, 4] (by decide))
    hup

private theorem alpha_beta_eq_three_of_vec024 {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    (w : Fin 5 → ℂ) (hw0 : w 0 ≠ 0)
    (h013 : ∀ x y : Fin 5 → ℂ, Z.prec x y 0 = 0 ∧ Z.prec x y 1 = 0 ∧ Z.prec x y 3 = 0)
    (hab : ∀ a b : Fin 3,
      Z.prec (![w, Pi.single 2 1, Pi.single 4 1] a)
        (![w, Pi.single 2 1, Pi.single 4 1] b) = 0)
    (hup : ∀ S : Submodule ℂ (Fin 5 → ℂ),
      (∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) → Module.finrank ℂ S ≤ 3) :
    alphaInv Z = 3 ∧ betaInv Z = 3 := by
  let v : Fin 3 → (Fin 5 → ℂ) := ![w, Pi.single 2 1, Pi.single 4 1]
  have hv1 : Pi.single (2 : Fin 5) (1 : ℂ) ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.subset_span ⟨1, rfl⟩
  have hv2 : Pi.single (4 : Fin 5) (1 : ℂ) ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.subset_span ⟨2, rfl⟩
  refine alpha_beta_eq_three
    (isIdeal_of_prec_mem5 fun x y ↦ by
      have heq : Z.prec x y = ![0, 0, Z.prec x y 2, 0, Z.prec x y 4] := by
        ext m; fin_cases m <;> simp [(h013 x y).1, (h013 x y).2.1, (h013 x y).2.2]
      rw [heq]
      exact vec5_two_four_mem_span hv1 hv2 _ _)
    ((isAbelian_span_range_iff v).mpr hab)
    (finrank_span_range_eq_of_tri v ![0, 2, 4]
      (fun a ↦ by fin_cases a <;> simp [v, hw0])
      (fun a b hab' ↦ by fin_cases a <;> fin_cases b <;> simp_all [v]))
    hup

private theorem finrank_le_three_of_heis_zero_three {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    (hc2 : ∀ x y : Fin 5 → ℂ, Z.prec x y 2 = x 0 * y 1 - x 1 * y 0)
    (hv1_piv : ∀ u x : Fin 5 → ℂ,
      u 2 = 0 → u 3 = 0 → x 0 = 0 → x 3 = 0 → Z.prec u x 4 = u 1 * x 2)
    (hv0_elim : ∀ S : Submodule ℂ (Fin 5 → ℂ), (∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) →
      ∀ u ∈ S, u 0 ≠ 0 → u 1 = 0 → u 2 = 0 → u 3 = 0 →
      ∀ x ∈ S, x 0 = 0 → x 3 = 0)
    (S : Submodule ℂ (Fin 5 → ℂ)) (hab : ∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) :
    Module.finrank ℂ S ≤ 3 := by
  by_contra hgt
  have hS : 4 ≤ Module.finrank ℂ S := by omega
  obtain ⟨u, hu, hune, hu2, hu3, hu4⟩ := exists_nonzero_mem_ker_three hS 2 3 4
  by_cases hu1 : u 1 = 0
  · have hu0 : u 0 ≠ 0 := by
      intro h0
      apply hune
      ext i; fin_cases i <;> simp [h0, hu1, hu2, hu3, hu4]
    have hle : Module.finrank ℂ S ≤ 3 :=
      finrank_le_three_of_proj_inj S 0 2 4 fun x hx hx0 hx2 hx4 ↦ by
        have h2 := congrFun (hab u hu x hx) 2
        rw [hc2 u x, hu1, zero_mul, sub_zero, Pi.zero_apply] at h2
        have hx1 : x 1 = 0 := (mul_eq_zero.mp h2).resolve_left hu0
        have hx3 : x 3 = 0 := hv0_elim S hab u hu hu0 hu1 hu2 hu3 x hx hx0
        ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4]
    omega
  · have hle : Module.finrank ℂ S ≤ 3 :=
      finrank_le_three_of_proj_inj S 1 3 4 fun x hx hx1 hx3 hx4 ↦ by
        have h2 := congrFun (hab u hu x hx) 2
        rw [hc2 u x, hx1, mul_zero, zero_sub, Pi.zero_apply, neg_eq_zero] at h2
        have hx0 : x 0 = 0 := (mul_eq_zero.mp h2).resolve_left hu1
        have h4 := congrFun (hab u hu x hx) 4
        rw [hv1_piv u x hu2 hu3 hx0 hx3, Pi.zero_apply] at h4
        have hx2 : x 2 = 0 := (mul_eq_zero.mp h4).resolve_left hu1
        ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4]
    omega

private theorem finrank_le_three_of_heis_pair {Z : ZinbielAlgebra ℂ (Fin 5 → ℂ)}
    (hc2 : ∀ x y : Fin 5 → ℂ, Z.prec x y 2 = x 0 * y 1 - x 1 * y 0)
    (hl4 : ∀ x y : Fin 5 → ℂ, x 0 = 0 → x 1 = 0 → Z.prec x y 4 = x 3 * y 2)
    (hr4 : ∀ x y : Fin 5 → ℂ, y 0 = 0 → y 1 = 0 → y 3 = 0 → Z.prec x y 4 = x 3 * y 2)
    (S : Submodule ℂ (Fin 5 → ℂ)) (hab : ∀ x ∈ S, ∀ y ∈ S, Z.prec x y = 0) :
    Module.finrank ℂ S ≤ 3 := by
  by_contra hgt
  have hS : 4 ≤ Module.finrank ℂ S := by omega
  obtain ⟨u, hu, hune, hu0, hu1, hu4⟩ := exists_nonzero_mem_ker_three hS 0 1 4
  obtain ⟨v, hv, hvne, hv2, hv3, hv4⟩ := exists_nonzero_mem_ker_three hS 2 3 4
  have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h01
    push Not at h01
    apply hvne
    ext i; fin_cases i <;> simp [h01.1, h01.2, hv2, hv3, hv4]
  by_cases hu3 : u 3 = 0
  · have hu2 : u 2 ≠ 0 := by
      intro h2
      apply hune
      ext i; fin_cases i <;> simp [hu0, hu1, h2, hu3, hu4]
    have hx3 : ∀ x ∈ S, x 3 = 0 := fun x hx ↦ by
      have h := congrFun (hab x hx u hu) 4
      rw [hr4 x u hu0 hu1 hu3, Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_right hu2
    rcases hv01 with hv0 | hv1
    · have hle : Module.finrank ℂ S ≤ 3 :=
        finrank_le_three_of_proj_inj S 0 2 4 fun x hx hx0 hx2 hx4 ↦ by
          have h2 := congrFun (hab v hv x hx) 2
          rw [hc2 v x, hx0, mul_zero, sub_zero, Pi.zero_apply] at h2
          have hx1 : x 1 = 0 := (mul_eq_zero.mp h2).resolve_left hv0
          ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3 x hx, hx4]
      omega
    · have hle : Module.finrank ℂ S ≤ 3 :=
        finrank_le_three_of_proj_inj S 1 2 4 fun x hx hx1 hx2 hx4 ↦ by
          have h2 := congrFun (hab v hv x hx) 2
          rw [hc2 v x, hx1, mul_zero, zero_sub, Pi.zero_apply, neg_eq_zero] at h2
          have hx0 : x 0 = 0 := (mul_eq_zero.mp h2).resolve_left hv1
          ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3 x hx, hx4]
      omega
  · have hy2 : ∀ y ∈ S, y 2 = 0 := fun y hy ↦ by
      have h := congrFun (hab u hu y hy) 4
      rw [hl4 u y hu0 hu1, Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left hu3
    rcases hv01 with hv0 | hv1
    · have hle : Module.finrank ℂ S ≤ 3 :=
        finrank_le_three_of_proj_inj S 0 3 4 fun y hy hy0 hy3 hy4 ↦ by
          have h2 := congrFun (hab v hv y hy) 2
          rw [hc2 v y, hy0, mul_zero, sub_zero, Pi.zero_apply] at h2
          have hy1 : y 1 = 0 := (mul_eq_zero.mp h2).resolve_left hv0
          ext i; fin_cases i <;> simp [hy0, hy1, hy2 y hy, hy3, hy4]
      omega
    · have hle : Module.finrank ℂ S ≤ 3 :=
        finrank_le_three_of_proj_inj S 1 3 4 fun y hy hy1 hy3 hy4 ↦ by
          have h2 := congrFun (hab v hv y hy) 2
          rw [hc2 v y, hy1, mul_zero, zero_sub, Pi.zero_apply, neg_eq_zero] at h2
          have hy0 : y 0 = 0 := (mul_eq_zero.mp h2).resolve_left hv1
          ext i; fin_cases i <;> simp [hy0, hy1, hy2 y hy, hy3, hy4]
      omega

end Helpers

/-! ### Algebras `Z₅³²`–`Z₅³⁷` -/

private def c532 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 2 => -1
  | 1, 3, 4 => 1
  | 3, 0, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅³²`. -/
noncomputable def Z5_32 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c532 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c532
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_32_prec_apply (x y : Fin 5 → ℂ) :
    Z5_32.prec x y =
      ![0, 0, x 0 * y 1 - x 1 * y 0, 0, x 0 * y 2 + x 1 * y 3 + x 3 * y 0] := by
  ext m; fin_cases m <;> simp [Z5_32, ofStruct_prec_apply, c532, Fin.sum_univ_five]; ring

/-- `α(Z₅³²) = 3` and `β(Z₅³²) = 3`. -/
theorem Z5_32_alpha_beta : alphaInv Z5_32 = 3 ∧ betaInv Z5_32 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ by
      by_contra hgt
      have hS : 4 ≤ Module.finrank ℂ S := by omega
      obtain ⟨v, hv, hvne, hv2, hv3, hv4⟩ := exists_nonzero_mem_ker_three hS 2 3 4
      by_cases hv0 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := by
          intro h1; apply hvne; ext i; fin_cases i <;> simp [hv0, h1, hv2, hv3, hv4]
        have hle : Module.finrank ℂ S ≤ 3 :=
          finrank_le_three_of_proj_inj S 1 2 4 fun x hx hx1 hx2 hx4 ↦ by
            have h2 := congrFun (hab x hx v hv) 2
            have hx0 : x 0 = 0 :=
              (mul_eq_zero.mp (by simpa [hv0] using h2)).resolve_right hv1
            have h4 := congrFun (hab v hv x hx) 4
            have hx3 : x 3 = 0 :=
              (mul_eq_zero.mp (by simpa [hv0, hv3] using h4)).resolve_left hv1
            ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4]
        omega
      · obtain ⟨u, hu, hune, hu0, hu1, hu4⟩ := exists_nonzero_mem_ker_three hS 0 1 4
        have huv4 := congrFun (hab u hu v hv) 4
        have hu3 : u 3 = 0 :=
          (mul_eq_zero.mp (by simpa [hu0, hu1] using huv4)).resolve_right hv0
        have hvu4 := congrFun (hab v hv u hu) 4
        have hu2 : u 2 = 0 :=
          (mul_eq_zero.mp (by simpa [hu0, hu3] using hvu4)).resolve_left hv0
        apply hune; ext i; fin_cases i <;> simp [hu0, hu1, hu2, hu3, hu4])

private def c533 (α : ℂ) : Fin 5 → Fin 5 → Fin 5 → ℂ
  | 0, 1, 2 => 1
  | 0, 3, 4 => α
  | 1, 0, 2 => -1
  | 1, 2, 4 => 1
  | 3, 0, 4 => 1
  | _, _, _ => 0

/-- The parametric 5-dimensional complex Zinbiel algebra `Z₅³³(α)`. -/
def Z5_33 (α : ℂ) : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (c533 α) <| isZinbielOp_of_two_four_ann5 (c533 α)
    (fun i j p hp2 hp4 ↦ by fin_cases i <;> fin_cases j <;> fin_cases p <;> simp_all [c533])
    (fun k m ↦ by fin_cases k <;> fin_cases m <;> simp [c533])
    (fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [c533])
    (fun i m ↦ by fin_cases i <;> fin_cases m <;> simp [c533])

@[simp] theorem Z5_33_prec_apply (α : ℂ) (x y : Fin 5 → ℂ) :
    (Z5_33 α).prec x y =
      ![0, 0, x 0 * y 1 - x 1 * y 0, 0, α * (x 0 * y 3) + x 1 * y 2 + x 3 * y 0] := by
  ext m; fin_cases m <;> simp [Z5_33, ofStruct_prec_apply, c533, Fin.sum_univ_five] <;> ring

/-- `α(Z₅³³(α)) = 3` and `β(Z₅³³(α)) = 3` for every `α : ℂ`. -/
theorem Z5_33_alpha_beta (α : ℂ) : alphaInv (Z5_33 α) = 3 ∧ betaInv (Z5_33 α) = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_heis_zero_three (by simp)
      (fun u x _ hu3 _ hx3 ↦ by simp [hu3, hx3])
      (fun S hab u hu hu0 _ hu2 hu3 x hx _ ↦ by
        have h4 := congrFun (hab x hx u hu) 4
        exact (mul_eq_zero.mp (by simpa [hu2, hu3] using h4)).resolve_right hu0))

private def c534 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 4 => 1
  | 0, 1, 2 => 1
  | 0, 3, 4 => -1
  | 1, 0, 2 => -1
  | 1, 2, 4 => 1
  | 3, 0, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅³⁴`. -/
noncomputable def Z5_34 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c534 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c534
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_34_prec_apply (x y : Fin 5 → ℂ) :
    Z5_34.prec x y =
      ![0, 0, x 0 * y 1 - x 1 * y 0, 0,
        x 0 * y 0 - x 0 * y 3 + x 1 * y 2 + x 3 * y 0] := by
  ext m; fin_cases m <;> simp [Z5_34, ofStruct_prec_apply, c534, Fin.sum_univ_five] <;> ring

/-- `α(Z₅³⁴) = 3` and `β(Z₅³⁴) = 3`. -/
theorem Z5_34_alpha_beta : alphaInv Z5_34 = 3 ∧ betaInv Z5_34 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_heis_zero_three (by simp)
      (fun u x _ hu3 hx0 hx3 ↦ by simp [hu3, hx0, hx3])
      (fun S hab u hu hu0 _ hu2 hu3 _ _ _ ↦ by
        have h4 := congrFun (hab u hu u hu) 4
        exact (hu0 (mul_self_eq_zero.mp (by simpa [hu2, hu3] using h4))).elim))

private def c535 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 1, 0, 2 => -1
  | 1, 2, 4 => 1
  | 1, 3, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅³⁵`. -/
noncomputable def Z5_35 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c535 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c535
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_35_prec_apply (x y : Fin 5 → ℂ) :
    Z5_35.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, 0, x 1 * y 2 + x 1 * y 3] := by
  ext m; fin_cases m <;> simp [Z5_35, ofStruct_prec_apply, c535, Fin.sum_univ_five]; ring

/-- `α(Z₅³⁵) = 4` and `β(Z₅³⁵) = 4`. -/
theorem Z5_35_alpha_beta : alphaInv Z5_35 = 4 ∧ betaInv Z5_35 = 4 :=
  dim5_alpha_beta_four_0234 Z5_35 (i := 0) (j := 1) (m := 2) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)

private def c536 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 4 => 1
  | 0, 1, 2 => 1
  | 1, 0, 2 => -1
  | 1, 2, 4 => 1
  | 3, 3, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅³⁶`. -/
noncomputable def Z5_36 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c536 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c536
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_36_prec_apply (x y : Fin 5 → ℂ) :
    Z5_36.prec x y =
      ![0, 0, x 0 * y 1 - x 1 * y 0, 0, x 0 * y 0 + x 1 * y 2 + x 3 * y 3] := by
  ext m; fin_cases m <;> simp [Z5_36, ofStruct_prec_apply, c536, Fin.sum_univ_five]; ring

/-- `α(Z₅³⁶) = 3` and `β(Z₅³⁶) = 3`. -/
theorem Z5_36_alpha_beta : alphaInv Z5_36 = 3 ∧ betaInv Z5_36 = 3 :=
  alpha_beta_eq_three_of_vec024 (Pi.single 0 1 + Complex.I • Pi.single 3 1) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> ext m <;> fin_cases m <;> simp)
    (finrank_le_three_of_heis_zero_three (by simp)
      (fun u x _ hu3 hx0 hx3 ↦ by simp [hu3, hx0, hx3])
      (fun S hab u hu hu0 _ hu2 hu3 _ _ _ ↦ by
        have h4 := congrFun (hab u hu u hu) 4
        exact (hu0 (mul_self_eq_zero.mp (by simpa [hu2, hu3] using h4))).elim))

private def c537 (α : ℂ) : Fin 5 → Fin 5 → Fin 5 → ℂ
  | 0, 0, 4 => α
  | 0, 1, 2 => 1
  | 0, 3, 4 => 1
  | 1, 0, 2 => -1
  | 1, 2, 4 => 1
  | 3, 3, 4 => 1
  | _, _, _ => 0

/-- The parametric 5-dimensional complex Zinbiel algebra `Z₅³⁷(α)`. -/
def Z5_37 (α : ℂ) : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (c537 α) <| isZinbielOp_of_two_four_ann5 (c537 α)
    (fun i j p hp2 hp4 ↦ by fin_cases i <;> fin_cases j <;> fin_cases p <;> simp_all [c537])
    (fun k m ↦ by fin_cases k <;> fin_cases m <;> simp [c537])
    (fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [c537])
    (fun i m ↦ by fin_cases i <;> fin_cases m <;> simp [c537])

@[simp] theorem Z5_37_prec_apply (α : ℂ) (x y : Fin 5 → ℂ) :
    (Z5_37 α).prec x y =
      ![0, 0, x 0 * y 1 - x 1 * y 0, 0,
        α * (x 0 * y 0) + x 0 * y 3 + x 1 * y 2 + x 3 * y 3] := by
  ext m; fin_cases m <;> simp [Z5_37, ofStruct_prec_apply, c537, Fin.sum_univ_five] <;> ring

/-- `α(Z₅³⁷(α)) = 3` and `β(Z₅³⁷(α)) = 3` for every `α : ℂ`. -/
theorem Z5_37_alpha_beta (α : ℂ) : alphaInv (Z5_37 α) = 3 ∧ betaInv (Z5_37 α) = 3 := by
  let P : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C α
  have hdeg : P.degree ≠ 0 := by
    have h2 : P.degree = 2 := by dsimp [P]; compute_degree!
    rw [h2]; decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg
  have hr_eq : r * r + r + α = 0 := by simpa [P, sq] using hr
  exact alpha_beta_eq_three_of_vec024 (Pi.single 0 1 + r • Pi.single 3 1) (by simp) (by simp)
    (fun a b ↦ by
      fin_cases a <;> fin_cases b
      · ext m; fin_cases m <;> simp
        linear_combination hr_eq
      all_goals simp)
    (finrank_le_three_of_heis_zero_three (by simp)
      (fun u x _ hu3 hx0 hx3 ↦ by simp [hu3, hx0, hx3])
      (fun S hab u hu hu0 hu1 _ hu3 x hx hx0 ↦ by
        have h4 := congrFun (hab u hu x hx) 4
        exact (mul_eq_zero.mp (by simpa [hx0, hu1, hu3] using h4)).resolve_left hu0))

/-! ### Algebras `Z₅³⁸`–`Z₅⁴⁵` -/

private def c538 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 1, 0, 2 => -1
  | 3, 2, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅³⁸`. -/
noncomputable def Z5_38 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c538 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c538
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_38_prec_apply (x y : Fin 5 → ℂ) :
    Z5_38.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, 0, x 3 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_38, ofStruct_prec_apply, c538, Fin.sum_univ_five]; ring

/-- `α(Z₅³⁸) = 3` and `β(Z₅³⁸) = 3`. -/
theorem Z5_38_alpha_beta : alphaInv Z5_38 = 3 ∧ betaInv Z5_38 = 3 :=
  dim5_alpha_beta_three_024 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_heis_pair (by simp) (by intro x y _ _; simp) (by intro x y _ _ _; simp))

private def c539 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 4 => 1
  | 0, 1, 2 => 1
  | 1, 0, 2 => -1
  | 3, 2, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅³⁹`. -/
noncomputable def Z5_39 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c539 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c539
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_39_prec_apply (x y : Fin 5 → ℂ) :
    Z5_39.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, 0, x 0 * y 0 + x 3 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_39, ofStruct_prec_apply, c539, Fin.sum_univ_five]; ring

/-- `α(Z₅³⁹) = 3` and `β(Z₅³⁹) = 3`. -/
theorem Z5_39_alpha_beta : alphaInv Z5_39 = 3 ∧ betaInv Z5_39 = 3 :=
  dim5_alpha_beta_three_124 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_heis_pair (by simp)
      (fun x y hx0 _ ↦ by simp [hx0])
      (fun x y hy0 _ _ ↦ by simp [hy0]))

private def c540 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 1, 4 => 1
  | 1, 0, 2 => -1
  | 3, 2, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁴⁰`. -/
noncomputable def Z5_40 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c540 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c540
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_40_prec_apply (x y : Fin 5 → ℂ) :
    Z5_40.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, 0, x 0 * y 1 + x 3 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_40, ofStruct_prec_apply, c540, Fin.sum_univ_five]; ring

/-- `α(Z₅⁴⁰) = 3` and `β(Z₅⁴⁰) = 3`. -/
theorem Z5_40_alpha_beta : alphaInv Z5_40 = 3 ∧ betaInv Z5_40 = 3 :=
  dim5_alpha_beta_three_024 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_heis_pair (by simp)
      (fun x y hx0 _ ↦ by simp [hx0])
      (fun x y _ hy1 _ ↦ by simp [hy1]))

private def c541 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 1, 0, 2 => -1
  | 1, 3, 4 => 1
  | 3, 2, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁴¹`. -/
noncomputable def Z5_41 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c541 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c541
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_41_prec_apply (x y : Fin 5 → ℂ) :
    Z5_41.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, 0, x 1 * y 3 + x 3 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_41, ofStruct_prec_apply, c541, Fin.sum_univ_five]; ring

/-- `α(Z₅⁴¹) = 3` and `β(Z₅⁴¹) = 3`. -/
theorem Z5_41_alpha_beta : alphaInv Z5_41 = 3 ∧ betaInv Z5_41 = 3 :=
  dim5_alpha_beta_three_024 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_heis_pair (by simp)
      (fun x y _ hx1 ↦ by simp [hx1])
      (fun x y _ _ hy3 ↦ by simp [hy3]))

private def c542 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 4 => 1
  | 0, 1, 2 => 1
  | 1, 0, 2 => -1
  | 1, 3, 4 => 1
  | 3, 2, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁴²`. -/
noncomputable def Z5_42 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c542 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c542
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_42_prec_apply (x y : Fin 5 → ℂ) :
    Z5_42.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, 0, x 0 * y 0 + x 1 * y 3 + x 3 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_42, ofStruct_prec_apply, c542, Fin.sum_univ_five]; ring

/-- `α(Z₅⁴²) = 3` and `β(Z₅⁴²) = 3`. -/
theorem Z5_42_alpha_beta : alphaInv Z5_42 = 3 ∧ betaInv Z5_42 = 3 :=
  dim5_alpha_beta_three_124 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_heis_pair (by simp)
      (fun x y hx0 hx1 ↦ by simp [hx0, hx1])
      (fun x y hy0 _ hy3 ↦ by simp [hy0, hy3]))

private def c543 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 1, 4 => 1
  | 1, 0, 2 => -1
  | 1, 3, 4 => 1
  | 3, 2, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁴³`. -/
noncomputable def Z5_43 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c543 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c543
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_43_prec_apply (x y : Fin 5 → ℂ) :
    Z5_43.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, 0, x 0 * y 1 + x 1 * y 3 + x 3 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_43, ofStruct_prec_apply, c543, Fin.sum_univ_five]; ring

/-- `α(Z₅⁴³) = 3` and `β(Z₅⁴³) = 3`. -/
theorem Z5_43_alpha_beta : alphaInv Z5_43 = 3 ∧ betaInv Z5_43 = 3 :=
  dim5_alpha_beta_three_024 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_heis_pair (by simp)
      (fun x y hx0 hx1 ↦ by simp [hx0, hx1])
      (fun x y _ hy1 hy3 ↦ by simp [hy1, hy3]))

private def c544 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 1, 0, 2 => -1
  | 1, 1, 4 => 1
  | 1, 3, 4 => 1
  | 3, 2, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁴⁴`. -/
noncomputable def Z5_44 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c544 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c544
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_44_prec_apply (x y : Fin 5 → ℂ) :
    Z5_44.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, 0, x 1 * y 1 + x 1 * y 3 + x 3 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_44, ofStruct_prec_apply, c544, Fin.sum_univ_five]; ring

/-- `α(Z₅⁴⁴) = 3` and `β(Z₅⁴⁴) = 3`. -/
theorem Z5_44_alpha_beta : alphaInv Z5_44 = 3 ∧ betaInv Z5_44 = 3 :=
  dim5_alpha_beta_three_024 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (finrank_le_three_of_heis_pair (by simp)
      (fun x y _ hx1 ↦ by simp [hx1])
      (fun x y _ hy1 hy3 ↦ by simp [hy1, hy3]))

private def c545 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 4 => 1
  | 0, 1, 2 => 1
  | 1, 0, 2 => -1
  | 1, 1, 4 => 1
  | 1, 3, 4 => 1
  | 3, 2, 4 => 1
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁴⁵`. -/
noncomputable def Z5_45 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c545 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c545
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_45_prec_apply (x y : Fin 5 → ℂ) :
    Z5_45.prec x y =
      ![0, 0, x 0 * y 1 - x 1 * y 0, 0, x 0 * y 0 + x 1 * y 1 + x 1 * y 3 + x 3 * y 2] := by
  ext m; fin_cases m <;> simp [Z5_45, ofStruct_prec_apply, c545, Fin.sum_univ_five] <;> ring

/-- `α(Z₅⁴⁵) = 3` and `β(Z₅⁴⁵) = 3`. -/
theorem Z5_45_alpha_beta : alphaInv Z5_45 = 3 ∧ betaInv Z5_45 = 3 :=
  alpha_beta_eq_three_of_vec024 (Pi.single 0 1 + Complex.I • Pi.single 1 1) (by simp) (by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> ext m <;> fin_cases m <;> simp)
    (finrank_le_three_of_heis_pair (by simp)
      (fun x y hx0 hx1 ↦ by simp [hx0, hx1])
      (fun x y hy0 hy1 hy3 ↦ by simp [hy0, hy1, hy3]))

/-! ### Algebras `Z₅⁴⁶`–`Z₅⁴⁷` -/

private def c546 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 0, 3, 4 => -1
  | 1, 0, 3 => 1
  | 1, 1, 2 => -1
  | 1, 2, 4 => -1
  | 1, 3, 4 => 1
  | 2, 1, 4 => -2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁴⁶`. -/
noncomputable def Z5_46 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c546 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c546
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_46_prec_apply (x y : Fin 5 → ℂ) :
    Z5_46.prec x y =
      ![0, 0, x 0 * y 1 - x 1 * y 1, x 1 * y 0,
        x 0 * y 2 - x 0 * y 3 - x 1 * y 2 + x 1 * y 3 - 2 * (x 2 * y 1)] := by
  ext m; fin_cases m <;> simp [Z5_46, ofStruct_prec_apply, c546, Fin.sum_univ_five] <;> ring

/-- `α(Z₅⁴⁶) = 3` and `β(Z₅⁴⁶) = 3`. -/
theorem Z5_46_alpha_beta : alphaInv Z5_46 = 3 ∧ betaInv Z5_46 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ by
      have hx1 : ∀ x ∈ S, x 1 = 0 := fun x hx ↦ by
        have h2 := congrFun (hab x hx x hx) 2
        have h3 := congrFun (hab x hx x hx) 3
        rw [Z5_46_prec_apply] at h2 h3
        change x 0 * x 1 - x 1 * x 1 = 0 at h2
        change x 1 * x 0 = 0 at h3
        have hsq : x 1 * x 1 = 0 := by linear_combination h3 - h2
        exact mul_self_eq_zero.mp hsq
      by_cases h0 : ∀ x ∈ S, x 0 = 0
      · refine finrank_le_three_of_proj_inj S 2 3 4 fun x hx hx2 hx3 hx4 ↦ ?_
        ext i; fin_cases i <;> simp [h0 x hx, hx1 x hx, hx2, hx3, hx4]
      · push Not at h0
        obtain ⟨v, hv, hv0⟩ := h0
        refine finrank_le_three_of_proj_inj S 0 3 4 fun y hy hy0 hy3 hy4 ↦ ?_
        have hv1 := hx1 v hv
        have hy1 := hx1 y hy
        have h4 := congrFun (hab v hv y hy) 4
        have hy2 : y 2 = 0 :=
          (mul_eq_zero.mp (by simpa [hv1, hy1, hy3] using h4)).resolve_left hv0
        ext i; fin_cases i <;> simp [hy0, hy1, hy2, hy3, hy4])

private def c547 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, 0, 2 => 1
  | 0, 1, 3 => 1
  | 0, 3, 4 => -1
  | 1, 0, 2 => -1
  | 1, 1, 3 => -1
  | 1, 3, 4 => 1
  | 2, 1, 4 => -1
  | 3, 0, 4 => -1
  | 3, 1, 4 => 2
  | _, _, _ => 0

/-- The 5-dimensional complex Zinbiel algebra `Z₅⁴⁷`. -/
noncomputable def Z5_47 : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  ofStruct (fun i j m ↦ ((c547 i j m : ℚ) : ℂ)) <|
    isZinbielOp_structPrec_intCast5 c547
      (by intro i j; fin_cases i <;> fin_cases j <;> decide +revert)

@[simp] theorem Z5_47_prec_apply (x y : Fin 5 → ℂ) :
    Z5_47.prec x y =
      ![0, 0, x 0 * y 0 - x 1 * y 0, x 0 * y 1 - x 1 * y 1,
        -(x 0 * y 3) + x 1 * y 3 - x 2 * y 1 - x 3 * y 0 + 2 * (x 3 * y 1)] := by
  ext m; fin_cases m <;> simp [Z5_47, ofStruct_prec_apply, c547, Fin.sum_univ_five] <;> ring

/-- `α(Z₅⁴⁷) = 3` and `β(Z₅⁴⁷) = 3`. -/
theorem Z5_47_alpha_beta : alphaInv Z5_47 = 3 ∧ betaInv Z5_47 = 3 :=
  dim5_alpha_beta_three_234 (by simp) (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun S hab ↦ by
      have hx01 : ∀ x ∈ S, x 1 = x 0 := fun x hx ↦ by
        have h2 := congrFun (hab x hx x hx) 2
        have h3 := congrFun (hab x hx x hx) 3
        rw [Z5_47_prec_apply] at h2 h3
        change x 0 * x 0 - x 1 * x 0 = 0 at h2
        change x 0 * x 1 - x 1 * x 1 = 0 at h3
        have hsq : (x 1 - x 0) * (x 1 - x 0) = 0 := by linear_combination h2 - h3
        exact sub_eq_zero.mp (mul_self_eq_zero.mp hsq)
      by_cases h0 : ∀ x ∈ S, x 0 = 0
      · refine finrank_le_three_of_proj_inj S 2 3 4 fun x hx hx2 hx3 hx4 ↦ ?_
        have hx0 := h0 x hx
        ext i; fin_cases i <;> simp [hx0, (hx01 x hx).trans hx0, hx2, hx3, hx4]
      · push Not at h0
        obtain ⟨v, hv, hv0⟩ := h0
        refine finrank_le_three_of_proj_inj S 0 2 4 fun x hx hx0 hx2 hx4 ↦ ?_
        have hx1 : x 1 = 0 := (hx01 x hx).trans hx0
        have hv1 := hx01 v hv
        have h4 := congrFun (hab x hx v hv) 4
        rw [Z5_47_prec_apply] at h4
        change -(x 0 * v 3) + x 1 * v 3 - x 2 * v 1 - x 3 * v 0 + 2 * (x 3 * v 1) = 0 at h4
        have h4' : x 3 * v 0 = 0 := by rw [hx0, hx1, hx2, hv1] at h4; linear_combination h4
        have hx3 : x 3 = 0 := (mul_eq_zero.mp h4').resolve_right hv0
        ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4])

end Papers.arxiv_2202_03214
